import Papers.HyssopQuartic
import Papers.HyssopShort
import Family.Zigzag
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Seventh
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
variable {z v h : ℝ}

def Q := Family.optimum (1/7) (-1)
def H := Family.bestStep (1/7) (-1)
def valuePolynomial (x : ℝ) := 64*x^4-368*x^3+668*x^2-493*x+128

lemma Q_eq : Q=Family.rho P z₀^2 := by
  rw [Q,optimum_interior valid,shape];rfl

lemma formula : Q=4*z₀^2*(z₀^2+4)/(z₀^4+14*z₀^2+1) := by
  rw [Q_eq,Family.rho,ratio_sq,curvature,← show v₀=Family.root P z₀ from rfl,v_formula]
  have hz := z_range.1
  field_simp
  ring

theorem value_root : valuePolynomial Q=0 := by
  rw [formula,valuePolynomial]
  have hz := root_polynomial
  unfold quartic at hz
  field_simp
  linear_combination (norm:=ring)
    4*(z₀^4-5*z₀^3-3*z₀^2-7*z₀-2)*(419*z₀^8+743*z₀^6-303*z₀^4+29*z₀^2+8)*hz

lemma H_eq : H=1+critical P z₀ := by rw [H,bestStep,dite_eq_left valid,shape];rfl
lemma H_square : (H+1)^2*z₀^2=Q := by
  have hz := z_range.1
  have ht : tau P z₀=z₀⁻¹ := by
    rw [← one_div,eq_div_iff hz.ne',mul_comm]
    exact star_product P
  have he : H+1=2*critK P z₀ := by
    rw [H_eq,← critical_eq,m]
    ring
  rw [he,mul_pow,critK_sq,← target_sq,← tau,ht,n,Q_eq]
  field_simp
  ring

lemma Q_digits : Q∈Ioo (0.65714073531147:ℝ) 0.65714073531148 := by
  let l : ℝ := 0.304035202063780368
  let u : ℝ := 0.304035202063780369
  have hl : l≤z₀ := z_bounds.1.le
  have hu : z₀≤u := z_bounds.2.le
  have h₀ : 0<l := by norm_num [l]
  have hz := z_range.1
  have h₁ := hz.trans_le hu
  rw [formula]
  constructor
  · apply lt_of_lt_of_le (b:=4*l^2*(l^2+4)/(u^4+14*u^2+1)) (by norm_num [l,u])
    gcongr
  apply lt_of_le_of_lt (b:=4*u^2*(u^2+4)/(l^4+14*l^2+1)) _ (by norm_num [l,u])
  gcongr

theorem H_digits : H∈Ioo (1.6662773558500:ℝ) 1.6662773558501 := by
  have hp : 0<H := zero_lt_one.trans_le (bestStep_mem valid.valid).1
  have hz := z_range.1
  constructor
  · by_contra! ht
    have hs : (H+1)^2*z₀^2≤(1.6662773558500+1)^2*0.304035202063780369^2 := by
      have he := z_bounds.2.le
      gcongr
    rw [H_square] at hs
    linarith only [hs,Q_digits.1]
  by_contra! ht
  have hs : (1.6662773558501+1)^2*0.304035202063780368^2≤(H+1)^2*z₀^2 := by
    have he := z_bounds.1.le
    gcongr
  rw [H_square] at hs
  linarith only [hs,Q_digits.2]

end PL01.Family.Seventh
