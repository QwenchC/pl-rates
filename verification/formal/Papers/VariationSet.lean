import Papers.Shortest
/-! The epigraph of all linearized wall variations. Bounded test functions
are used on the index set with its discrete topology. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X Y U : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open BoundedContinuousFunction

structure Tick (ι : Type*) (T : ℝ) where
  lab : ι
  pt : ℝ
  atTime : pt ∈ Icc 0 T

instance : TopologicalSpace (Tick ι T) := ⊥
instance : DiscreteTopology (Tick ι T) := ⟨rfl⟩

abbrev Readout (ι : Type*) (T : ℝ) := Tick ι T →ᵇ ℝ
abbrev Report (E ι : Type*) (T : ℝ) := E × Readout ι T × ℝ

def Arena.lin (P : Arena E ι) (X : ℝ → E) (δ : ℝ) (j : Tick ι P.T) (Y : ℝ → E) :=
  P.slack j.lab j.pt (X j.pt)-δ+⟪P.normal j.lab (X j.pt),Y j.pt-X j.pt⟫

def changes (P : Arena E ι) (X : ℝ → E) (L : ℝ → ℝ) (δ : ℝ) : Set (Report E ι P.T) :=
  {r | ∃ Y M, Pilot P.T P.x Y M ∧ Y P.T-P.y=r.1 ∧ M P.T-L P.T ≤ r.2.2 ∧
    ∀ j, P.lin X δ j Y ≤ r.2.1 j}

omit [Fintype ι]
lemma Arena.lin_avg (P : Arena E ι) (X Y Z : ℝ → E) (δ : ℝ) (j : Tick ι P.T) (h : u+v=1) :
    P.lin X δ j (fun t => u • Y t+v • Z t)=u*P.lin X δ j Y+v*P.lin X δ j Z := by
  unfold lin
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    inner_sub_right,inner_sub_right]
  linear_combination -(P.slack j.lab j.pt (X j.pt)-δ-⟪P.normal j.lab (X j.pt),X j.pt⟫)*h

lemma Arena.lin_le (P : Arena E ι) (X Y : ℝ → E) (δ : ℝ) (j : Tick ι P.T) :
    P.lin X δ j Y ≤ P.slack j.lab j.pt (Y j.pt)-δ := by
  rw [P.tangent j.lab j.pt (X j.pt) (Y j.pt),lin]
  linarith only [mul_nonneg P.hl (sq_nonneg ‖Y j.pt-X j.pt‖)]

lemma convex_changes (P : Arena E ι) (X : ℝ → E) (L : ℝ → ℝ) (δ : ℝ) :
    Convex ℝ (changes P X L δ) := by
  rintro r ⟨Y,M,hY,he,hb,hy⟩ z ⟨Z,N,hZ,hf,hc,hz⟩ u v hu hv h
  refine ⟨_,_,hY.mix hZ hu hv h,?_,?_,?_⟩
  · change _ = u • r.1+v • z.1
    rw [← he,← hf,smul_sub,smul_sub,← add_sub_add_comm,← add_smul,h,one_smul]
  · change _ ≤ u*r.2.2+v*z.2.2
    linarith only [mul_le_mul_of_nonneg_left hb hu,mul_le_mul_of_nonneg_left hc hv,
      congrArg (fun r => r*L P.T) h]
  intro j
  rw [P.lin_avg _ _ _ _ _ h]
  exact add_le_add (mul_le_mul_of_nonneg_left (hy _) hu) (mul_le_mul_of_nonneg_left (hz _) hv)

omit [InnerProductSpace ℝ E] in
lemma close_estimate (h : Pilot T x X L) (g : Pilot T x Y M) (ht : t ∈ Icc (0:ℝ) T) :
    ‖Y t-X t‖ ≤ 2*T := by
  have ha := norm_sub_le_norm_sub_add_norm_sub (Y t) x (X t)
  rw [norm_sub_rev x] at ha
  linarith [(g.cost ht).1,(g.cost ht).2,(h.cost ht).1,(h.cost ht).2,ht.2]

lemma Best.no_strict (H : Best P δ X L) (g : Pilot P.T P.x Y M) (he : Y P.T=P.y)
    (hr : 0 < r) (hl : M P.T < L P.T) (hh : ∀ j, P.lin X δ j Y ≤ -r) : False := by
  let B := P.l/2*(2*P.T)^2
  have hn : 0 ≤ B := by have := P.hl;unfold B;positivity
  let q := min 1 (r/(1+B))
  have hq : 0 < q := by unfold q;positivity
  have q1 : q ≤ 1 := min_le_left _ _
  have qe : q*B ≤ r := by
    have hh' := (le_div_iff₀ (by positivity : 0 < 1+B)).mp
      (show q ≤ r/(1+B) from min_le_right _ _)
    linarith
  have hm := H.pilot.mix g (sub_nonneg.mpr q1) hq.le (by ring : 1-q+q=1)
  have ht := H.least _ _ hm (by rw [he,H.hit,← add_smul,sub_add_cancel,one_smul]) ?_
  · linarith only [ht,mul_lt_mul_of_pos_left hl hq]
  intro i t ht
  have hu : P.slack i t (X t)-δ+⟪P.normal i (X t),Y t-X t⟫ ≤ -r := hh ⟨i,t,ht⟩
  have hy : P.l/2*‖Y t-X t‖^2 ≤ B := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (close_estimate H.pilot g ht) 2)
    (div_nonneg P.hl (by norm_num))
  rw [P.tangent i t (X t),show (1-q) • X t+q • Y t-X t=q • (Y t-X t) by module,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left (H.clears i t ht) (sub_nonneg.mpr q1),
    mul_le_mul_of_nonneg_left hu hq.le,mul_le_mul_of_nonneg_left qe hq.le,
    mul_le_mul_of_nonneg_left hy (sq_nonneg q)]

end PL01.Family.Interp.Billiard
