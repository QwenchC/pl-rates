import Family.YView
import Family.XStrong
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

/-- Closed arc displacement in the unscaled parameters. -/
def height (κ : Param) (z v : ℝ) :=
  if κ.m=0 then M z*(J v-J z)/(2*κ.a)
  else ratio κ z v*(sin (angle κ z v)-v*cos (angle κ z v))/κ.m

def time (κ : Param) (z v : ℝ) := (1-ratio κ z v)/κ.a
def speed (κ : Param) (z v : ℝ) := ratio κ z v*v/(κ.a*(κ.b+v^2))
def turn (κ : Param) (v : ℝ) := κ.b/(κ.b+v^2)

lemma turn_pos (κ : Param) (v : ℝ) : 0<turn κ v :=
  div_pos κ.bpos (add_pos_of_pos_of_nonneg κ.bpos (sq_nonneg _))
lemma speed_pos (κ : Param) (z : ℝ) (hv : 0<v) : 0<speed κ z v :=
  div_pos (mul_pos (ratio_pos ..) hv)
    (mul_pos κ.ha (add_pos_of_pos_of_nonneg κ.bpos (sq_nonneg _)))

lemma speed_eq (κ : Param) (z v : ℝ) :
    κ.A * speed κ z v=ratio κ z v*v*turn κ v := by
  have := κ.ha
  have := κ.bpos
  unfold speed turn Param.A
  field_simp
  linear_combination -ratio κ z v*v*κ.brel

lemma time_der (κ : Param) (z v : ℝ) : HasDerivAt (time κ z) (speed κ z v) v := by
  unfold time
  simpa [speed,div_eq_mul_inv,mul_inv,mul_comm,mul_left_comm,mul_assoc] using
    ((ratio_der κ z v).const_sub 1).div_const κ.a

lemma height_start (κ : Param) (z : ℝ) : height κ z z=0 := by
  simp only [height,angle_start,sin_arctan,cos_arctan]
  split <;> ring

lemma height_der (κ : Param) (z v : ℝ) :
    HasDerivAt (height κ z) (speed κ z v*sin (angle κ z v)) v := by
  have := κ.ha
  have := κ.bpos
  unfold height
  by_cases hm : κ.m=0
  · simp only [ite_eq_left hm]
    convert (((J_der v).sub_const (J z)).const_mul (M z)).div_const (2*κ.a) using 1 <;> try rfl
    have hb : κ.b=1 := by rw [Param.b,Param.A,hm,add_zero,div_self κ.ha.ne']
    rw [speed,angle_convex hm,ratio_convex hm,hb,sin_arctan]
    change M z/M v*v/(κ.a*(1+v^2))*(v/M v)=_
    have := Mpos v
    field_simp
    rw [Msq]
    ring
  simp only [ite_eq_right hm]
  convert ((ratio_der κ z v).mul ((angle_der κ z v).sin.sub
    ((hasDerivAt_id' v).mul (angle_der κ z v).cos))).div_const κ.m using 1 <;> try rfl
  simp only [Pi.sub_apply,Pi.mul_apply]
  unfold speed
  field_simp
  linear_combination -ratio κ z v*v*sin (angle κ z v)*κ.brel

end Relative.Direct
end PL01.Family
