import Papers.Companion
/-! Strict curvature and distance from the identity for the comparison objective. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q : ℝ} 
variable {K L : ℝ}

namespace Gate
variable (D : Gate E K)

lemma bound (o : E) (hC : 0 < C) (hK : 0 < K) (ht : 0 < t) (h : t+C*K ≤ 1)
    (he : C*K=(1-t)/2) (ht' : t < 1) (hc : c ∈ Ioo (0:ℝ) 1) (hδ : 1-t ≤ c/16) :
    Companion (D.shifted o ht hC h) o c ((1-t)/2) := by
  have h0 (x) : ‖D.g x‖ ≤ K*‖x‖ := by simpa only [D.slope_zero hK,sub_zero] using D.lip x 0
  have h1 : C*K ≤ t := by linarith only [hc.2,hδ,he]
  constructor
  · simp [shifted,D.base]
  · simp [shifted,D.slope_zero hK]
  · intro x y
    have h2 := (abs_le.mp (D.quad hK (x-o) (y-o))).1
    rw [sub_sub_sub_cancel_right] at h2
    have h3 := norm_add_sq_real (x-o) (y-x)
    rw [show x-o+(y-x)=y-o by abel] at h3
    simp only [shifted,inner_add_left,real_inner_smul_left]
    rw [h3]
    linarith only [mul_le_mul_of_nonneg_left h2 hC.le,mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖y-x‖)]
  · intro x y
    simp only [shifted]
    rw [add_sub_add_comm,← smul_sub,← smul_sub,sub_sub_sub_cancel_right]
    apply le_trans (norm_add_le _ _)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht,abs_of_pos hC]
    have hh := D.lip (x-o) (y-o)
    rw [sub_sub_sub_cancel_right] at hh
    linarith only [congrArg (fun z => z*‖x-y‖) he,mul_le_mul_of_nonneg_left hh hC.le]
  · intro y
    change ‖t • (y-o)+C • D.g (y-o)-(y-o)‖ ≤ _
    rw [show t • (y-o)+C • D.g (y-o)-(y-o)=(t-1) • (y-o)+C • D.g (y-o) by module]
    apply le_trans (norm_add_le _ _)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr ht'),abs_of_pos hC]
    have hu : -(t-1)+C*K ≤ c/8 := by linarith only [he,hδ,hc.1]
    linarith only [mul_le_mul_of_nonneg_right hu (norm_nonneg (y-o)),
      mul_le_mul_of_nonneg_left (h0 (y-o)) hC.le]
  · intro y
    simp only [shifted]
    have hu : 1-c ≤ t := by linarith only [hc.1,hδ]
    linarith only [mul_nonneg hC.le (D.nn (y-o)),mul_le_mul_of_nonneg_right hu (sq_nonneg ‖y-o‖)]
  intro y
  have ht0 := (abs_le.mp (D.quad hK 0 (y-o))).2
  rw [D.base,D.slope_zero hK,inner_zero_left,sub_zero,sub_zero,sub_zero] at ht0
  simp only [shifted]
  linarith only [mul_le_mul_of_nonneg_left ht0 hC.le,mul_le_mul_of_nonneg_right h (sq_nonneg ‖y-o‖)]

end Gate

end PL01.Family.Ties
