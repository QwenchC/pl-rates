import Papers.AffineEliminate
/-! Two polynomial identities at the optimum. The optimization equation cancels the common factor z². -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Rates
variable {κ : Param} {a b c d e t z w x y r p l v K : ℝ}

def denStar (κ : Param) (z : ℝ) := κ.n^2+(κ.b-2*κ.m*κ.n)*z^2+κ.m^2*(z^2)^2

lemma value_star (κ : Param) :
    rho κ (starZ κ)^2*denStar κ (starZ κ)=(starZ κ)^2*(κ.b+starZ κ^2) := by
  have hp := (star_spec κ).1
  have he : denStar κ (starZ κ)=(starZ κ)^2*(κ.b+root κ (starZ κ)^2) := by
    rw [denStar,← star_root,starV]
    field_simp;ring
  have h := ratio_pair κ (starZ κ)
  rw [he];linear_combination -(starZ κ)^2*h

lemma step_star (κ : Param) :
    critK κ (starZ κ)^2*denStar κ (starZ κ)=κ.n^2*(κ.b+starZ κ^2) := by
  let z := starZ κ
  have hp : 0<z := (star_spec κ).1
  have hm := Mpos z
  have he : (z*M (tau κ z))^2=M z^2 := by
    rw [mul_pow,Msq,Msq,mul_add,← mul_pow,star_product]
    ring
  have hq : (z*critK κ z)^2=(κ.n*rho κ z)^2 := by
    rw [critK,show z*(κ.n*rho κ z*M (tau κ z) / M z)=(κ.n*rho κ z)*(z*M (tau κ z))/M z by ring,
      div_pow,mul_pow,he]
    field_simp
  rw [mul_pow,mul_pow] at hq
  change critK κ z^2*denStar κ z=κ.n^2*(κ.b+z^2)
  apply mul_left_cancel₀ (sq_pos_of_pos hp).ne'
  have hh : rho κ z^2*denStar κ z=z^2*(κ.b+z^2) := value_star κ
  linear_combination denStar κ z*hq + κ.n^2*hh

end PL01.Family.RealSigns.Rates
