import Papers.ArcAdvance
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Direct
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {κ : Param} {P : ℝ}

lemma zero_time (κ : Param) (z : ℝ) : time κ z z=0 := by
  rw [time,ratio,div_self (radius_pos κ _).ne',sub_self,zero_div]

lemma rise_der (κ : Param) (z v : ℝ) :
    HasDerivAt (fun w => time κ z w*sin (angle κ z w)-height κ z w)
      (time κ z v*(cos (angle κ z v)*turn κ v)) v := by
  convert ((time_der κ z v).mul (angle_der κ z v).sin).sub (height_der κ z v) using 1 <;> try rfl
  unfold turn
  ring

def reserve (κ : Param) (z v : ℝ) :=
  ratio κ z v*v*sin (angle κ z v)-κ.A*time κ z v*cos (angle κ z v)

lemma reserve_der (κ : Param) (z v : ℝ) :
    HasDerivAt (reserve κ z) ((ratio κ z v+κ.A*time κ z v)*turn κ v*sin (angle κ z v)) v := by
  have D : HasDerivAt (fun w => ratio κ z w*w) (ratio κ z v*turn κ v) v := by
    convert (ratio_der κ z v).mul (hasDerivAt_id' v) using 1 <;> try rfl
    have := κ.bpos
    unfold turn
    field_simp
    ring
  convert (D.mul (angle_der κ z v).sin).sub
    (((time_der κ z v).const_mul κ.A).mul (angle_der κ z v).cos) using 1 <;> try rfl
  rw [speed_eq]
  unfold turn
  ring

namespace Inside
variable (U : Inside κ z v)
include U

lemma ht : height κ z v<time κ z v*sin (angle κ z v) := by
  have h := U.increase (rise_der κ z) (fun w A => mul_pos A.time_pos
    (mul_pos A.cos_pos (turn_pos _ _)))
  rw [zero_time,zero_mul,height_start,sub_zero] at h
  exact sub_pos.mp h

lemma tilt : κ.A*time κ z v*cos (angle κ z v)<ratio κ z v*v*sin (angle κ z v) := by
  have h := U.increase (reserve_der κ z) (fun w A => mul_pos (mul_pos
    (add_pos (ratio_pos ..) (mul_pos κ.Apos A.time_pos)) (turn_pos ..)) A.sin_pos)
  have h0 : 0 ≤ reserve κ z z := by
    rw [reserve,zero_time,mul_zero,zero_mul,sub_zero,angle_start]
    exact mul_nonneg (mul_nonneg (ratio_pos ..).le U.base)
      (sin_nonneg_of_nonneg_of_le_pi (arctan_nonneg.mpr U.base)
        (by linarith only [arctan_lt_pi_div_two z,pi_pos]))
  exact sub_pos.mp (h0.trans_lt h)

lemma pc_lt : tangent κ z v*M z*cos (angle κ z v+arctan z) <
    time κ z v*cos (angle κ z v) := by
  have D : tangent κ z v*M z*sin (angle κ z v+arctan z)=height κ z v := by
    rw [tangent_eq,mul_assoc,div_mul_cancel₀ _ (mul_pos (Mpos z) U.st).ne']
  rw [mul_assoc,sin_turn] at D
  rw [mul_assoc,cos_turn]
  have hp : tangent κ z v<time κ z v := lt_of_mul_lt_mul_right
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg U.base U.cos_pos.le)) U.proj_pos.le)
      (D.trans_lt U.ht)) U.sin_pos.le
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg U.base U.sin_pos.le)) U.proj_pos.le)
      (mul_lt_mul_of_pos_right hp U.cos_pos)

lemma positive :
    tangent κ z v*M z*cos (angle κ z v+arctan z)*turn κ v <
      speed κ z v*sin (angle κ z v) := by
  apply (mul_lt_mul_of_pos_right U.pc_lt (turn_pos κ v)).trans
  apply (mul_lt_mul_iff_right₀ κ.Apos).mp
  rw [← mul_assoc κ.A (speed κ z v),speed_eq]
  linarith only [mul_lt_mul_of_pos_right U.tilt (turn_pos κ v)]

end Inside

end Relative.Direct
end PL01.Family
