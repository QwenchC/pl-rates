import Family.Alignment
/-! A quantitative margin in the sector of the stationary one-arc pattern. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}

lemma quadratic_test (C : Pattern κ d r) (hr : 0 < r) :
    1/(1+2*κ.a) ≤ r := by
  have ha := C.pos
  have hd : d ≤ r := by nlinarith [C.d_bound]
  have h1 : 1-(1+d)*κ.p ≤ r := by
    have he : (1-(1+d)*κ.p)^2 ≤ r^2 := C.quad_bound le_rfl κ.pl_lt
    nlinarith
  unfold Param.p at h1
  field_simp at h1 ⊢
  nlinarith

lemma trig_bound {z : ℝ} (ha : 0 < a) (hz : 1/(3*(1+2*a)) ≤ z) (hz' : z ≤ 1) :
    (1-a)/2 < 2*z/(1+z^2) := by
  let w := 1/(3*(1+2*a))
  have hw : 0 < w := by unfold w;positivity
  have h1 : w ≤ z := hz
  have h2 : w ≤ 1/3 := by unfold w;gcongr;linarith
  have h3 : 1+z*w ≤ 2 := by nlinarith
  have h4 : (1-a)/2 < 3/(5*(1+2*a)) := by
    field_simp
    nlinarith [sq_nonneg (4*a-1)]
  have h5 : 3/(5*(1+2*a)) ≤ 2*w/(1+w^2) := by
    rw [show 3/(5*(1+2*a))=9/5*w by unfold w;field_simp;ring,le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.le h2 2) hw.le]
  apply h4.trans_le (h5.trans _)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ 1-z*w by linarith)]

lemma sector_test (C : Pattern κ d r) (hm : 0 < κ.m)
    (hc : cos C.sumAng = 0) (hP : C.P=r) (hρ : C.ρ=r) :
    (1-κ.a)/2 < cos C.turn := by
  have har := C.angle_rel hc hP hρ
  unfold k Param.n at har
  have ha := C.pos
  have hr : 0 < r := hρ ▸ C.ratio
  have hr' : r < 1 := hρ ▸ C.ratio'
  have hz : C.z ≤ 1 := by
    have h := mul_nonneg (mul_nonneg hm.le C.step) C.base
    nlinarith
  have hz' : 1/(3*(1+2*κ.a)) ≤ C.z := by
    rw [show 1/(3*(1+2*κ.a))=1/(1+2*κ.a)/3 by field_simp]
    apply le_trans (div_le_div_of_nonneg_right (quadratic_test C hr) (by norm_num))
    have hk : 1+κ.m*d ≤ 3/2 := by nlinarith [κ.hm,C.step']
    nlinarith only [har,mul_le_mul_of_nonneg_right hk C.base,
      mul_le_mul_of_nonneg_right κ.hm hr.le]
  have he : cos C.turn=2*C.z/(1+C.z^2) := by
    rw [show C.turn=C.sumAng-(arctan C.z+arctan C.z) by unfold Pattern.turn Pattern.sumAng;ring,
      cos_sub,hc,C.sin_right hc,sin_add,cos_arctan,sin_arctan]
    have h : √(1+C.z^2)^2=1+C.z^2 := Real.sq_sqrt (by positivity)
    field_simp
    nlinarith [congrArg (fun w => C.z*w) h]
  rw [he]
  exact trig_bound ha hz' hz

lemma zig_tilt (hm : 0 < κ.m) : (1-κ.a)/2 < cos (zig κ).turn :=
  sector_test (zig κ) hm (zig_cos κ) rfl rfl

end PL01.Family.Ties
