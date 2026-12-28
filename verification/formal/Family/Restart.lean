import Family.Momentum
/-! Original units, uniformity, repetition and direct comparison to all constant steps. -/
open Real Set Filter WithLp
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {κ : Param} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {F : Smooth E} {x y z o : E} {t α B D u₀ : ℝ}


variable {L μ ν f₀ p ℓ γ β R : ℝ} {f : E → ℝ} {g : E → E}

def PairBound.{v} (L μ ν β R : ℝ) : Prop :=
  ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g : E → E} {f₀ : ℝ}, Objective f g L μ f₀ → Lower f g ν →
      ∀ x, f (pair (optimal L μ ν) β g x)-f₀ ≤ R*(f x-f₀)

lemma pair_normalize (B : Objective f g L μ f₀) (hL : 0 < L) (β h : ℝ) :
    pair h β (B.normalize hL).g = pair (h/L) β g := by
  have he : gd h (B.normalize hL).g = gd (h/L) g := by
    ext y
    change y-h • L⁻¹ • g y = y-(h/L) • g y
    rw [smul_smul,div_eq_mul_inv]
  funext x
  unfold pair
  rw [he]

lemma Range.interior (H : Range L μ ν) (hm : μ < L) (hv : ν < μ) :
    Interior (μ/L) (ν/L) :=
  ⟨H.valid.hp,(div_lt_one H.pos).mpr hm,H.valid.hl,(div_lt_div_iff_of_pos_right H.pos).mpr hv⟩

theorem restart_gain (H : Range L μ ν) (hm : μ < L) (hv : ν < μ) :
    ∃ β₀ > 0, ∀ β ∈ Ioc (0:ℝ) β₀, ∃ R ∈ Ioo (0:ℝ) (lineRate L μ ν^2),
      PairBound.{u} L μ ν β R := by
  have hi := H.interior hm hv
  obtain ⟨β₀,hβ₀,hβ⟩ := (param hi).momentum.{u}
  refine ⟨β₀,hβ₀,?_⟩
  intro β hb
  obtain ⟨R,hR,hr⟩ := hβ β hb
  refine ⟨R,?_,?_⟩
  · rw [lineRate,optimum_interior hi]
    exact hR
  intro E _ _ _ f g f₀ B hl x
  have hh := hr (B.normalize H.pos) (by rw [param_p];exact B.normalized_pl H.pos)
    (by rw [param_lower];exact normalize_lower B H.pos hl) (B.normalized_nn H.pos) x
  rw [pair_normalize B H.pos] at hh
  have he : (1+(param hi).d)/L=optimal L μ ν := by
    rw [optimal,bestStep,dite_eq_left hi];rfl
  rw [he] at hh
  change L⁻¹*(f (pair (optimal L μ ν) β g x)-f₀) ≤ R*(L⁻¹*(f x-f₀)) at hh
  rw [mul_left_comm R] at hh
  exact le_of_mul_le_mul_left hh (inv_pos.mpr H.pos)

theorem PairBound.repeat (P : PairBound.{u} L μ ν β R) (hR : 0 ≤ R)
    (B : Objective f g L μ f₀) (hl : Lower f g ν) (x : E) (N : ℕ) :
    f ((pair (optimal L μ ν) β g)^[N] x)-f₀ ≤ R^N*(f x-f₀) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (P B hl _).trans (mul_le_mul_of_nonneg_left ih hR)

theorem PairBound.odd (P : PairBound.{u} L μ ν β R) (hR : 0 ≤ R) (H : Range L μ ν)
    (B : Objective f g L μ f₀) (hl : Lower f g ν) (x : E) (N : ℕ) :
    f (gd (optimal L μ ν) g ((pair (optimal L μ ν) β g)^[N] x))-f₀ ≤
    lineRate L μ ν*R^N*(f x-f₀) := by
  rw [mul_assoc]
  exact (best_bound H B hl _).trans
    (mul_le_mul_of_nonneg_left (P.repeat hR B hl x N) (optimum_nn _ _))

theorem compare_constant (H : Range L μ ν) (hR : R ∈ Ioo (0:ℝ) (lineRate L μ ν^2))
    (γ : ℝ) {N : ℕ} (hN : 0 < N) :
    R^N < sSup (results L μ ν γ (2*N)) ∧
    lineRate L μ ν*R^N < sSup (results L μ ν γ (2*N+1)) := by
  rw [(worst_case H _ _).csSup_eq,(worst_case H _ _).csSup_eq]
  have hc (n : ℕ) (hn : 0 < n) : lineRate L μ ν^n ≤ rate (μ/L) (ν/L) (γ*L)^n := by
    by_cases he : γ*L=bestStep (μ/L) (ν/L)
    · rw [he];exact le_rfl
    exact (optimal_N H.valid he hn).le
  have hq : 0 < lineRate L μ ν := lt_of_le_of_ne (optimum_nn _ _) (by
    intro he
    have ht := hR.1.trans hR.2
    rw [← he] at ht
    norm_num at ht)
  have he : R^N < lineRate L μ ν^(2*N) := by
    rw [pow_mul]
    exact pow_lt_pow_left₀ hR.2 hR.1.le hN.ne'
  refine ⟨he.trans_le (hc _ (by omega)),lt_of_lt_of_le ?_ (hc _ (by omega))⟩
  rw [pow_succ']
  exact mul_lt_mul_of_pos_left he hq

#print axioms restart_gain
#print axioms compare_constant
end PL01.Family
