import Family.Derivative
/-! Initial subinterval of the middle regime. The terminal normal is zero,
and the arc is followed by a straight segment of possibly zero length. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {v : ℝ}
def lowK (κ : Param) (v : ℝ) := ratio κ 0 v /
  dslope (fun u => sin (angle κ 0 u)) 0 v
def lowP (κ : Param) (v : ℝ) := if κ.m=0 then M v*dslope J 0 v/(2*κ.a)
  else (ratio κ 0 v-lowK κ v*cos (angle κ 0 v))/κ.m
def lowR (κ : Param) (v : ℝ) := (ratio κ 0 v+κ.a*lowP κ v)/(1+κ.a)
def lowD (κ : Param) (v : ℝ) := if κ.m=0 then (1-dslope arctan 0 v)/(2*κ.a)
  else (lowK κ v-1)/κ.m

lemma J_pos (hv : 0 < v) : 0 < J v := by
  have h : StrictMonoOn J (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun x _ => (J_der x).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    rw [(J_der x).deriv]
    positivity
  simpa [J] using h (le_refl (0:ℝ)) hv.le hv

lemma alpha_diff (hm : κ.m ≠ 0) (hv : 0 < v) :
    0 < (angle κ 0 v-arctan v)/κ.m := by
  let f (x : ℝ) := (angle κ 0 x - arctan x)/κ.m
  have h : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · unfold f angle
      fun_prop
    intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    have hd : HasDerivAt f ((κ.b/(κ.b+x^2)-1/(1+x^2))/κ.m) x :=
      ((angle_der κ 0 x).sub (hasDerivAt_arctan x)).div_const _
    have hb := κ.bpos
    have ha := κ.ha
    have he : (κ.b/(κ.b+x^2)-1/(1+x^2))/κ.m =
        x^2/(κ.a*(κ.b+x^2)*(1+x^2)) := by
      field_simp
      linear_combination x^2*κ.brel
    rw [hd.deriv,he]
    positivity
  simpa [f] using h (le_refl (0:ℝ)) hv.le hv

lemma F_short (κ : Param) (hv : 0 < v) (hle : v ≤ root κ 0) : F κ 0 v ≤ 0 := by
  rcases hle.eq_or_lt with he|he
  · rw [he,root_eq κ le_rfl]
  · exact (F_left κ le_rfl hv he).le

lemma alpha_range (κ : Param) (hv : 0 < v) (hle : v ≤ root κ 0) :
    angle κ 0 v ∈ Ioo 0 (π/2) := by
  have h := angle_mono κ 0 hv
  rw [angle_start,arctan_zero] at h
  have h' := (angle_mono κ 0).monotone hle
  rw [root_angle κ le_rfl] at h'
  exact ⟨h,h'.trans_lt (arctan_lt_pi_div_two _)⟩

lemma low_sin (κ : Param) (hv : 0 < v) (hle : v ≤ root κ 0) :
    0 < sin (angle κ 0 v) :=
  sin_pos_of_pos_of_lt_pi (alpha_range κ hv hle).1
    ((alpha_range κ hv hle).2.trans (by linarith [pi_pos]))

lemma low_cos (κ : Param) (hv : 0 < v) (hle : v ≤ root κ 0) :
    0 < cos (angle κ 0 v) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos,(alpha_range κ hv hle).1],(alpha_range κ hv hle).2⟩

lemma sin_scale {x m : ℝ} (hp : -π < x) (hq : x < π) (h : 0 < x/m) :
    0 < sin x/m := by
  rcases div_pos_iff.mp h with h'|h'
  · exact div_pos (sin_pos_of_pos_of_lt_pi h'.1 hq) h'.2
  · exact div_pos_of_neg_of_neg (sin_neg_of_neg_of_neg_pi_lt h'.1 hp) h'.2

lemma low_angle1 (hm : κ.m ≠ 0) (hv : 0 < v) (hle : v ≤ root κ 0) :
    0 < (sin (angle κ 0 v)-v*cos (angle κ 0 v))/κ.m := by
  have hh := alpha_range κ hv hle
  have hp := sin_scale (by linarith [hh.1,arctan_lt_pi_div_two v,pi_pos])
    (by linarith [hh.2,arctan_pos.mpr hv,pi_pos]) (alpha_diff hm hv)
  rw [sin_sub,cos_arctan,sin_arctan] at hp
  have hh' := mul_pos hp (Mpos v)
  refine hh'.trans_eq ?_
  have := Mpos v
  unfold M at *
  field_simp

lemma low_angle2 (hm : κ.m ≠ 0) (hv : 0 < v) (hle : v ≤ root κ 0) :
    (κ.n*sin (angle κ 0 v)-v*cos (angle κ 0 v))/κ.m ≤ 0 := by
  have hn := κ.npos
  have hf := F_short κ hv hle
  rw [F,ite_eq_right hm,target,mul_zero,add_zero] at hf
  have ht := arctan_pos.mpr (div_pos hv hn)
  have hh := alpha_range κ hv hle
  let t := v/κ.n
  have hp : sin (angle κ 0 v-arctan t)/κ.m ≤ 0 := by
    rcases hf.eq_or_lt with he|he
    · have he' := (div_eq_zero_iff.mp he).resolve_right hm
      unfold t
      rw [he',sin_zero,zero_div]
    have h1 := neg_pos.mpr he
    rw [← neg_div,neg_sub] at h1
    have h2 := sin_scale (by linarith [hh.2,pi_pos]) (by linarith [hh.1,arctan_lt_pi_div_two (v/κ.n),pi_pos]) h1
    rw [← neg_sub,sin_neg,neg_div] at h2
    exact (neg_pos.mp h2).le
  rw [sin_sub,cos_arctan,sin_arctan] at hp
  have h3 := mul_nonpos_of_nonpos_of_nonneg hp (mul_pos hn (Mpos t)).le
  refine le_trans (le_of_eq ?_) h3
  have := Mpos t
  unfold M t at *
  field_simp

lemma lowK_at_zero (κ : Param) : lowK κ 0 = 1 := by
  have hb := κ.bpos
  rw [lowK,dslope_same,(angle_der κ 0 0).sin.deriv,angle_start,arctan_zero,cos_zero,
    ratio,div_self (radius_pos κ _).ne']
  simp [hb.ne']

lemma lowK_eq (κ : Param) (hv : 0 < v) : lowK κ v = ratio κ 0 v*v/sin (angle κ 0 v) := by
  rw [lowK,dslope_of_ne _ hv.ne',slope_def_field,angle_start,arctan_zero,sin_zero,sub_zero,sub_zero]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

lemma lowK_cont (κ : Param) : ContinuousOn (lowK κ) (Icc 0 (root κ 0)) := by
  have hb := κ.bpos
  have hf : Continuous (dslope (fun u => sin (angle κ 0 u)) 0) := by
    rw [← continuousOn_univ,continuousOn_dslope univ_mem]
    exact ⟨by unfold angle;fun_prop,(angle_der κ 0 0).sin.differentiableAt⟩
  apply ContinuousOn.div (fun x _ => (ratio_der κ 0 x).continuousAt.continuousWithinAt)
    hf.continuousOn
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,dslope_same,(angle_der κ 0 0).sin.deriv,angle_start]
    simp [hb.ne']
  · rw [dslope_of_ne _ h.ne',slope_def_field,angle_start,arctan_zero,sin_zero,sub_zero,sub_zero]
    exact (div_pos (low_sin κ h hx.2) h).ne'

def lowK' (κ : Param) (v : ℝ) := ratio κ 0 v*(κ.b/(κ.b+v^2))*
  (sin (angle κ 0 v)-v*cos (angle κ 0 v))/sin (angle κ 0 v)^2

lemma lowK_der (κ : Param) (hv : 0 < v) (hl : v ≤ root κ 0) :
    HasDerivAt (lowK κ) (lowK' κ v) v := by
  have hb := κ.bpos
  have hs := low_sin κ hv hl
  have hd := ((ratio_der κ 0 v).mul (hasDerivAt_id' v)).div (angle_der κ 0 v).sin hs.ne'
  have hh : HasDerivAt (fun x => ratio κ 0 x*x/sin (angle κ 0 x)) (lowK' κ v) v := by
    convert hd using 1 <;> try rfl
    simp only [lowK',Pi.mul_apply]
    field_simp
    ring
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hv] with x hx
  exact lowK_eq κ hx

lemma lowK_convex (hm : κ.m=0) (hv : 0 < v) : lowK κ v=1 := by
  rw [lowK_eq κ hv,angle_convex hm,sin_arctan,ratio_convex hm,Mzero]
  change 1/M v*v/(v/M v)=1
  have := Mpos v
  field_simp

lemma lowP_convex (hm : κ.m=0) (hv : 0 < v) :
    lowP κ v=M v*J v/(2*κ.a*v) := by
  rw [lowP,ite_eq_left hm,dslope_of_ne _ hv.ne',slope_def_field,
    show J 0=0 by simp [J],sub_zero,sub_zero]
  have := κ.ha
  field_simp

lemma lowD_convex (hm : κ.m=0) (hv : 0 < v) :
    lowD κ v=(1-arctan v/v)/(2*κ.a) := by
  rw [lowD,ite_eq_left hm,dslope_of_ne _ hv.ne',slope_def_field,arctan_zero,sub_zero,sub_zero]

lemma lowK_start (κ : Param) (hv : 0 < v) : 1+κ.m*lowD κ v=lowK κ v := by
  by_cases hm : κ.m=0
  · rw [hm,zero_mul,add_zero,lowK_convex hm hv]
  rw [lowD,ite_eq_right hm,mul_div_cancel₀ _ hm,add_sub_cancel]

lemma lowP_mul (κ : Param) (hv : 0 < v) :
    κ.m*lowP κ v=ratio κ 0 v-lowK κ v*cos (angle κ 0 v) := by
  by_cases hm : κ.m=0
  · rw [hm,zero_mul,lowK_convex hm hv,ratio_convex hm,Mzero,angle_convex hm,cos_arctan,one_mul]
    exact (sub_self _).symm
  rw [lowP,ite_eq_right hm,mul_div_cancel₀ _ hm]

lemma lowP_range (κ : Param) (hv : 0 < v) (hl : v ≤ root κ 0) :
    0 < lowP κ v ∧ lowP κ v ≤ ratio κ 0 v := by
  have ha := κ.ha
  have hρ := ratio_pos κ 0 v
  have hs := low_sin κ hv hl
  by_cases hm : κ.m=0
  · have hf := F_short κ hv hl
    have hp := Mpos v
    rw [F,ite_eq_left hm,show J 0=0 by simp [J],sub_zero,add_zero,sub_nonpos,
      ← Msq v] at hf
    rw [lowP_convex hm hv,ratio_convex hm,Mzero]
    have hh := J_pos hv
    constructor
    · positivity
    · field_simp at hf ⊢
      linarith only [hf]
  have h1 := mul_pos (div_pos hρ hs) (low_angle1 hm hv hl)
  have h2 := mul_nonpos_of_nonneg_of_nonpos (div_pos hρ hs).le (low_angle2 hm hv hl)
  constructor
  · refine h1.trans_eq ?_
    rw [lowP,ite_eq_right hm,lowK_eq κ hv]
    field_simp
  · rw [← sub_nonpos]
    refine le_trans (le_of_eq ?_) h2
    rw [lowP,ite_eq_right hm,lowK_eq κ hv,Param.n]
    field_simp
    ring

#print axioms lowP_range
end PL01.Family
