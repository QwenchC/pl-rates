import Family.WCert
/-! Two real arc parameters and their two displacement projections. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
variable {κ : Param} {P ρ : ℝ}

/-- Two supplied scalars z,v, independent of the error requested in a query.
    The two projections give the terminal tangent size and the induced step. -/
def tangent (κ : Param) (z v : ℝ) :=
  let A := angle κ z v
  let S := sin (A+arctan z)
  if κ.m=0 then (J v-J z)/(2*κ.a*S)
  else ratio κ z v*(sin A-v*cos A)/(κ.m*M z*S)

def advance (κ : Param) (z v : ℝ) :=
  let A := angle κ z v
  if κ.m=0 then (1-(ratio κ z v)^2)/(2*κ.a*M z*M z)
  else (ratio κ z v*(cos A+v*sin A)/M z-1)/κ.m

structure Card (κ : Param) (z v P h : ℝ) : Prop where
  base : 0 ≤ z
  later : z < v
  half : angle κ z v < π/2
  pos : 0 < P
  proj : P = tangent κ z v
  span : h = 1+advance κ z v-P*cos (angle κ z v+arctan z)
  moves : 1 < h

lemma cos_turn (a z : ℝ) :
    M z*cos (a+arctan z)=cos a-z*sin a := by
  rw [cos_add,cos_arctan,sin_arctan]
  change M z*(cos a*(1/M z)-sin a*(z/M z))=_
  have := Mpos z
  field_simp

lemma sin_turn (a z : ℝ) :
    M z*sin (a+arctan z)=sin a+z*cos a := by
  rw [sin_add,cos_arctan,sin_arctan]
  change M z*(sin a*(1/M z)+cos a*(z/M z))=_
  have := Mpos z
  field_simp

lemma projections {s c m M d : ℝ}
    (hc : s^2+c^2=1) (hp : m*P*(s+z*c)=ρ*(s-v*c))
    (hd : (1+m*d)*M=ρ*(c+v*s)-m*P*(c-z*s)) :
    (1+m*d)*M*c=ρ-m*P ∧ (1+m*d)*M*s=v*ρ+m*(z*P) := by
  rw [hd]
  constructor
  · linear_combination (ρ-m*P)*hc+s*hp
  · linear_combination (v*ρ+m*(z*P))*hc-c*hp

namespace Card
variable (A : Card κ z v P h)
include A

lemma sin_pos : 0<sin (angle κ z v+arctan z) := by
  have ha := angle_mono κ z A.later
  rw [angle_start] at ha
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith only [arctan_nonneg.mpr A.base,ha]
  linarith only [A.half,arctan_lt_pi_div_two z]

lemma coords :
    (1+κ.m*(h-1))*M z*cos (angle κ z v)=ratio κ z v-κ.m*P ∧
    (1+κ.m*(h-1))*M z*sin (angle κ z v)=v*ratio κ z v+κ.m*(z*P) := by
  have hp := A.proj
  have hs := A.span
  unfold tangent at hp
  unfold advance at hs
  dsimp only at hp hs
  have hm := Mpos z
  have ha := A.sin_pos
  by_cases h0 : κ.m=0
  · rw [h0,angle_convex h0,cos_arctan,sin_arctan,ratio_convex h0]
    change (1+0*(h-1))*M z*(1/M v)=M z/M v-0*P ∧
      (1+0*(h-1))*M z*(v/M v)=v*(M z/M v)+0*(z*P)
    constructor <;> ring
  rw [ite_eq_right h0,eq_div_iff (mul_ne_zero (mul_ne_zero h0 hm.ne') ha.ne')] at hp
  rw [ite_eq_right h0] at hs
  apply projections (sin_sq_add_cos_sq (angle κ z v))
  · rw [← sin_turn]
    linear_combination hp
  rw [← cos_turn,hs]
  field_simp
  ring

lemma convex_coords (hm : κ.m=0) :
    -(1-(ratio κ z v)^2)/(2*κ.a*M z)+(h-1)*M z =
        -P*cos (arctan v)+z*P*sin (arctan v) ∧
    M z*(J v-J z)/(2*κ.a)=P*sin (arctan v)+z*P*cos (arctan v) := by
  have hp := A.proj
  have hs := A.span
  have ha := A.sin_pos
  have hu := κ.ha
  have hz := Mpos z
  simp only [tangent,advance,ite_eq_left hm] at hp hs
  rw [eq_div_iff (by positivity)] at hp
  have ht := cos_turn (angle κ z v) z
  have hq := sin_turn (angle κ z v) z
  rw [angle_convex hm] at hp hs ht hq
  constructor
  · rw [hs]
    field_simp
    linear_combination -2*κ.a*M z*P*ht
  rw [div_eq_iff (by positivity),← hp]
  linear_combination 2*κ.a*P*hq

end Card
end Relative
end PL01.Family
