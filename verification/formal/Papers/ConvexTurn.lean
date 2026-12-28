import Papers.DirectBest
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
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

namespace Flat

def φ (z v : ℝ) := arctan v-arctan z
def θ (z v : ℝ) := arctan v+arctan z

lemma sinφ (z v : ℝ) : sin (φ z v)=(v-z)/(M v*M z) := by
  rw [φ,sin_sub,sin_arctan,sin_arctan,cos_arctan,cos_arctan]
  change v/M v*(1/M z)-1/M v*(z/M z)=_
  rw [div_mul_div_comm,div_mul_div_comm,← sub_div,mul_one,one_mul]

lemma sinθ (z v : ℝ) : sin (θ z v)=(v+z)/(M v*M z) := by
  rw [θ,sin_add,sin_arctan,sin_arctan,cos_arctan,cos_arctan]
  change v/M v*(1/M z)+1/M v*(z/M z)=_
  rw [div_mul_div_comm,div_mul_div_comm,← add_div,mul_one,one_mul]

lemma cosθ (z v : ℝ) : cos (θ z v)=(1-v*z)/(M v*M z) := by
  rw [θ,cos_add,sin_arctan,sin_arctan,cos_arctan,cos_arctan]
  change 1/M v*(1/M z)-v/M v*(z/M z)=_
  rw [div_mul_div_comm,div_mul_div_comm,← sub_div,mul_one]

variable (hm : κ.m=0)
include hm

lemma size (z v : ℝ) : ratio κ z v=cos (θ z v)+sin (θ z v)*z := by
  rw [ratio_convex hm,cosθ,sinθ]
  have := Mpos v
  have := Mpos z
  field_simp
  rw [Msq]
  ring

lemma forward (z v : ℝ) :
    2*κ.a*advance κ z v=sin (θ z v)*sin (φ z v) := by
  simp only [advance,ite_eq_left hm,ratio_convex hm,sinθ,sinφ]
  have := Mpos v
  have := Mpos z
  have := κ.ha
  field_simp
  simp only [Msq]
  ring

lemma lateral (U : Inside κ z v) :
    2*κ.a*tangent κ z v*sin (θ z v)=φ z v-cos (θ z v)*sin (φ z v) := by
  have hs := U.st
  rw [angle_convex hm] at hs
  have := κ.ha
  have hy : J v-J z=φ z v-cos (θ z v)*sin (φ z v) := by
    rw [J,J,cosθ,sinφ,φ,div_mul_div_comm,mul_mul_mul_comm,← sq,← sq,Msq,Msq]
    field_simp
    ring
  rw [← hy]
  simp only [tangent,ite_eq_left hm,angle_convex hm,θ]
  field_simp

end Flat

end Relative.Direct
end PL01.Family
