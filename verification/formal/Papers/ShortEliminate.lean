import Papers.QuadraticNumbers
/-! Eliminating the short-branch coordinate. No transcendence input is used here. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Rates
variable {κ : Param} {a b c d e t z w x y r p l v K : ℝ}

lemma flat_low_eq (hm : κ.m=0) (hv : 0<v) :
    (1-2*κ.a*lowD κ v)*M v^2+ (-(2*(1+κ.a)*lowR κ v))*M v+1=0 := by
  have ha := κ.ha
  have hx := Mpos v
  rw [lowR_convex hm hv,lowD_convex hm hv,J]
  rw [← Msq]
  field_simp;ring

lemma short_cos (κ : Param) (hv : 0<v) :
    κ.b*ratio κ 0 v-κ.m/κ.p*lowR κ v=lowK κ v*cos (angle κ 0 v) := by
  have ha := κ.ha
  rw [lowR,Param.p]
  field_simp
  linear_combination ratio κ 0 v*κ.brel-κ.a*lowP_mul κ hv

lemma short_sin (hv : v∈Ioc 0 (root κ 0)) :
    lowK κ v*sin (angle κ 0 v)=ratio κ 0 v*v := by
  rw [lowK_eq κ hv.1,div_mul_cancel₀ _ (low_sin κ hv.1 hv.2).ne']

lemma short_sq (κ : Param) (v : ℝ) :
    (ratio κ 0 v*v)^2=κ.b*(1-ratio κ 0 v^2) := by
  have hb := κ.bpos
  rw [mul_pow,ratio_sq];field_simp;ring

lemma short_quad (hv : v∈Ioc 0 (root κ 0)) :
    let q := κ.m/κ.p*lowR κ v
    (κ.b^2-κ.b)*ratio κ 0 v^2+ (-(2*κ.b*q))*ratio κ 0 v+
      (κ.b+q^2-lowK κ v^2)=0 := by
  have he : (κ.b*ratio κ 0 v-κ.m/κ.p*lowR κ v)^2+(ratio κ 0 v*v)^2=lowK κ v^2 := by
    rw [short_cos κ hv.1,← short_sin hv,mul_pow,mul_pow,← mul_add,
      cos_sq_add_sin_sq,mul_one]
  dsimp only
  rw [short_sq] at he
  linarith

end PL01.Family.RealSigns.Rates
