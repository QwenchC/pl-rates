import Papers.ArcConcave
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

def projDer (κ : Param) (z v : ℝ) :=
  (speed κ z v*sin (angle κ z v)-tangent κ z v*M z*cos (angle κ z v+arctan z)*turn κ v)/
    (M z*sin (angle κ z v+arctan z))

def stepAt (κ : Param) (z v : ℝ) :=
  1+advance κ z v-tangent κ z v*cos (angle κ z v+arctan z)
def stepDer (κ : Param) (z v : ℝ) :=
  (speed κ z v*z/(M z)^2+tangent κ z v*turn κ v)/sin (angle κ z v+arctan z)

lemma trig (a z : ℝ) : M z*(cos a*sin (a+arctan z)-sin a*cos (a+arctan z))=z := by
  rw [mul_sub,mul_left_comm, mul_left_comm (M z) (sin a),sin_turn,cos_turn]
  linear_combination z*sin_sq_add_cos_sq a

namespace Inside
variable (U : Inside κ z v)
include U

lemma projection : HasDerivAt (tangent κ z) (projDer κ z v) v := by
  rw [show tangent κ z=(fun w => height κ z w/(M z*sin (angle κ z w+arctan z))) from
    funext (tangent_eq κ z)]
  have Q := mul_pos (Mpos z) U.st
  convert (height_der κ z v).div (((angle_der κ z v).add_const
    (arctan z)).sin.const_mul (M z)) Q.ne' using 1 <;> try rfl
  have := Mpos z
  have := U.st
  rw [projDer,tangent_eq,turn]
  field_simp

lemma motion : HasDerivAt (stepAt κ z) (stepDer κ z v) v := by
  convert ((advance_der κ z v).const_add 1).sub
    (U.projection.mul ((angle_der κ z v).add_const (arctan z)).cos) using 1 <;> try rfl
  have := Mpos z
  have := U.st
  rw [stepDer,projDer,turn]
  field_simp
  linear_combination -speed κ z v*trig (angle κ z v) z -
    tangent κ z v*(M z)^2*(κ.b/(κ.b+v^2))*sin_sq_add_cos_sq (angle κ z v+arctan z)

lemma proj_move : 0<projDer κ z v :=
  div_pos (sub_pos.mpr U.positive) (mul_pos (Mpos z) U.st)

lemma step_move : 0<stepDer κ z v :=
  div_pos (add_pos_of_nonneg_of_pos
    (div_nonneg (mul_nonneg (speed_pos κ _ U.pos).le U.base) (sq_nonneg _))
    (mul_pos U.proj_pos (turn_pos ..))) U.st

end Inside

end Relative.Direct
end PL01.Family
