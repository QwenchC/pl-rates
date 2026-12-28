import Papers.GustQuery
open Real Set Filter Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Growth
open Fixed
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {V : Submodule ℝ E}
variable {t u v x y w z r s d h e l k b c m₀ q p g θ τ δ η ε χ ρ J N : ℝ}
variable {A B C P Q U Y Z R G f o i j : E}
variable {D : Ref E} {T : Observation E}

def outputs (D : Ref E) (t : ℝ) (j f : E) :=
  Submodule.span ℝ ({D.gen,reply D t j f} : Set E)

def Supporting (D : Ref E) (t : ℝ) (j f R : E) : Prop :=
  Minor D.F D.h R ∧ ⟪R,D.gen⟫=0 ∧ ⟪R,reply D t j f⟫=0

theorem supporting (H : Control D N) (hs : ∀ x∈outputs D t j f, D.h≤D.F.f x) :
    ∃ R, Supporting D t j f R := by
  obtain ⟨R,hm,hr⟩ := output_support H.model.1 hs
  exact ⟨R,hm,hr _ (Submodule.subset_span (by simp)),hr _ (Submodule.subset_span (by simp))⟩

/-- The unperturbed ordinary positions and the whole bounded interval of
bend positions have one uniform constant. -/
def Position (D : Ref E) (N t : ℝ) (j : E) : Prop :=
  (∃ i∈Icc (0:ℝ) N, t=(1+i)⁻¹ ∧ j=0) ∨
  (∃ v∈Icc (-N) N, ∃ η∈Icc (0:ℝ) D.r,t=1 ∧ j=(-η*v*a) • D.gen)

lemma Position.to_query (pos : Position D N t j) (H : Control D N) (ha : ‖D.A‖≤N)
    (he : ε≤D.r^2) (hf : ‖f‖≤ε*‖negGrad D.F (t • (D.y+j))‖) :
    Query D (buffer N) t j f := by
  have hn := H.np
  have hr := H.rn
  have ht := hf.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have hm : 1+N≤buffer N := by unfold buffer;nlinarith only [H.big]
  rcases pos with ⟨x,hx,rfl,rfl⟩|⟨v,hv,η,hη,rfl,rfl⟩
  · have h₁ : 1≤1+x := by linarith only [hx.1]
    have h₀ : 0<1+x := zero_lt_one.trans_le h₁
    refine ⟨inv_pos.mpr h₀,inv_le_one_of_one_le₀ h₁,?_,?_,ht⟩
    · rw [← div_eq_mul_inv,le_div_iff₀ h₀]
      linarith only [hx.2,hm]
    rw [norm_zero,buffer]
    positivity
  refine ⟨one_pos,le_rfl,by linarith only [hn,hm],?_,ht⟩
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_neg,abs_of_nonneg hη.1,abs_of_pos ap]
  have hy : |v|≤N := abs_le.mpr hv
  have hu := mul_le_mul hη.2 hy (abs_nonneg _) hr
  have hu' := (mul_le_of_le_one_right (mul_nonneg hη.1 (abs_nonneg v)) au.le).trans hu
  have h := mul_le_mul hu' (read_space H ha) (norm_nonneg _) (mul_nonneg hr hn.le)
  unfold buffer
  linarith only [h,mul_nonneg (sq_nonneg N) hr]

def constant (N : ℝ) := boundCost (buffer (buffer N))

theorem size (H : Control D N) (ha : ‖D.A‖≤N) (pos : Position D N t j)
    (he : ε≤D.r^2) (hf : ‖f‖≤ε*‖negGrad D.F (t • (D.y+j))‖)
    (h : Supporting D t j f R) :
    Estimates D (perturb D t j) (R-D.C) (constant N) := by
  have H' := H.mono (buffer_ge H.big)
  have F := pos.to_query H ha he hf
  have hq := F.seen H' (ha.trans (buffer_ge H.big)) h.1 h.2.1 h.2.2
  have h2 := estimates (H'.mono (buffer_ge H'.big)) hq
  exact h2

theorem growth (H : Control D N) (ha : ‖D.A‖≤N) (pos : Position D N t j)
    (he : ε≤D.r^2) (hf : ‖f‖≤ε*‖negGrad D.F (t • (D.y+j))‖)
    (hs : ∀ x∈outputs D t j f, D.h≤D.F.f x) :
    ∃ Q, Supporting D t j f (D.C+Q) ∧ Estimates D (perturb D t j) Q (constant N) := by
  obtain ⟨R,hR⟩ := supporting H hs
  exact ⟨R-D.C,by rw [add_sub_cancel];exact hR,size H ha pos he hf hR⟩

end PL01.Family.Coin.Noise.Growth
