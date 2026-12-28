import Papers.Shaft
/-! Drift of the dual vector controlled by the increments of the mass. -/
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
open scoped Classical
namespace Dual
variable (D : Dual P δ X L) [FiniteDimensional ℝ E]

lemma local_estimate (hst : s ≤ t) (z : E) (f : ι → ℝ)
    (hf : ∀ j : Tick ι P.T, s ≤ j.pt → j.pt<t → ⟪P.normal j.lab (X j.pt),z⟫ ≤ f j.lab) :
    ⟪D.shaft t-D.shaft s,z⟫ ≤ ∑ i,f i*(D.mass t i-D.mass s i) := by
  rw [D.pay,← D.range_value]
  apply D.mono
  intro j
  rw [BoundedContinuousFunction.sub_apply,tail_apply D.best.pilot,tail_apply D.best.pilot,range_apply hst]
  by_cases hs : s ≤ j.pt
  · by_cases ht : t ≤ j.pt
    · simp [hs,ht,not_lt.mpr ht]
    simpa [hs,ht,lt_of_not_ge ht] using hf j hs (lt_of_not_ge ht)
  simp [hs,show ¬t ≤ j.pt by exact fun h => hs (hst.trans h)]

lemma drift (hs : s ∈ Icc (0:ℝ) P.T) (_ht : t ∈ Icc (0:ℝ) P.T) (hst : s ≤ t) (z : E) :
    ⟪D.shaft t-D.shaft s,z⟫ ≤ ∑ i,
      (⟪P.normal i (X s),z⟫+P.l*(t-s)*‖z‖)*(D.mass t i-D.mass s i) := by
  apply D.local_estimate hst
  intro j h1 h2
  rw [← sub_le_iff_le_add',← inner_sub_left]
  apply (real_inner_le_norm _ _).trans
  rw [P.normals]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hi := D.best.pilot.short hs j.atTime
  rw [abs_of_nonneg (sub_nonneg.mpr h1)] at hi
  exact mul_le_mul_of_nonneg_left (hi.trans (by linarith)) P.hl

lemma drift_norm (hs : s ∈ Icc (0:ℝ) P.T) (_ht : t ∈ Icc (0:ℝ) P.T) (hst : s ≤ t)
    (hk : ∀ i, ∀ q ∈ Icc 0 P.T, ‖P.normal i (X q)‖ ≤ b) :
    ‖D.shaft t-D.shaft s‖ ≤ b*((∑ i,D.mass t i)-(∑ i,D.mass s i)) := by
  let u := D.shaft t-D.shaft s
  have hv := D.local_estimate hst u (fun _ => b*‖u‖)
    (fun j _ _ => (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hk j.lab _ j.atTime) (norm_nonneg _)))
  change ⟪u,u⟫ ≤ _ at hv
  rw [real_inner_self_eq_norm_sq,← Finset.mul_sum,Finset.sum_sub_distrib] at hv
  rcases (norm_nonneg u).eq_or_lt with he|he
  · change ‖u‖ ≤ _
    rw [← he,← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_nonneg fun i _ => mul_nonneg ((norm_nonneg _).trans (hk i _ hs))
      (sub_nonneg.mpr (D.grows hst i))
  apply le_of_mul_le_mul_right _ he
  change ‖u‖ * ‖u‖ ≤ _
  linarith

end Dual

end PL01.Family.Interp.Billiard
