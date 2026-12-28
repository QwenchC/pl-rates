import PL01.Limit
/-! Initial subinterval of the middle regime. The terminal normal is zero,
and the arc is followed by a straight segment of possibly zero length. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01
variable {a v : ℝ}
def lowK (a v : ℝ) := ratio a 0 v /
  dslope (fun u => sin (angle a 0 u)) 0 v
def lowP (a v : ℝ) := 2*(ratio a 0 v-lowK a v*cos (angle a 0 v))
def lowR (a v : ℝ) := (ratio a 0 v+a*lowP a v)/(1+a)
def lowD (a v : ℝ) := 2*lowK a v-2

lemma alpha_pos (ha : 0 < a) (hv : 0 < v) : arctan v < angle a 0 v := by
  let f (x : ℝ) := angle a 0 x - arctan x
  have h : StrictMonoOn f (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
    · unfold f angle
      fun_prop
    intro x hx
    rw [interior_Ici,mem_Ioi] at hx
    have hd : HasDerivAt f (b a/(b a+x^2)-1/(1+x^2)) x :=
      (angle_der ha 0 x).sub (hasDerivAt_arctan x)
    rw [hd.deriv,sub_pos]
    have hb := bpos ha
    field_simp
    linarith only [mul_pos (sub_pos.mpr (b_gt ha)) (pow_pos hx 2)]
  have hh := h (le_refl (0:ℝ)) hv.le hv
  simpa [f] using hh

lemma alpha_half (ha : 0 < a) (hv : 0 < v) (hle : v ≤ root a 0) :
    angle a 0 v ≤ arctan (2*v) := by
  rcases hle.eq_or_lt with he|he
  · rw [he,root_angle ha le_rfl,add_zero]
  · have h := F_left ha le_rfl hv he
    rw [F,add_zero,sub_neg] at h
    exact h.le

lemma alpha_range (ha : 0 < a) (hv : 0 < v) (hle : v ≤ root a 0) :
    angle a 0 v ∈ Ioo 0 (π/2) :=
  ⟨(arctan_pos.mpr hv).trans (alpha_pos ha hv),
    (alpha_half ha hv hle).trans_lt (arctan_lt_pi_div_two _)⟩

lemma low_sin (ha : 0 < a) (hv : 0 < v) (hle : v ≤ root a 0) :
    0 < sin (angle a 0 v) :=
  sin_pos_of_pos_of_lt_pi (alpha_range ha hv hle).1
    ((alpha_range ha hv hle).2.trans (by linarith [pi_pos]))

lemma low_cos (ha : 0 < a) (hv : 0 < v) (hle : v ≤ root a 0) :
    0 < cos (angle a 0 v) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos,(alpha_range ha hv hle).1],(alpha_range ha hv hle).2⟩

lemma low_angle1 (ha : 0 < a) (hv : 0 < v) (hle : v ≤ root a 0) :
    v*cos (angle a 0 v) < sin (angle a 0 v) := by
  have hp := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (alpha_pos ha hv))
    (by linarith [pi_pos,(alpha_range ha hv hle).2,arctan_pos.mpr hv])
  rw [sin_sub,cos_arctan,sin_arctan] at hp
  field_simp at hp
  linarith only [hp]

lemma low_angle2 (ha : 0 < a) (hv : 0 < v) (hle : v ≤ root a 0) :
    sin (angle a 0 v) ≤ 2*v*cos (angle a 0 v) := by
  have hp := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (alpha_half ha hv hle))
    (by linarith [pi_pos,arctan_lt_pi_div_two (2*v),(alpha_range ha hv hle).1])
  rw [sin_sub,cos_arctan,sin_arctan] at hp
  field_simp at hp
  linarith only [hp]

lemma lowK_at_zero (ha : 0 < a) : lowK a 0 = 1 := by
  have hb := bpos ha
  rw [lowK,dslope_same,(angle_der ha 0 0).sin.deriv,angle_start,arctan_zero,cos_zero,
    ratio,div_self (radius_pos ha _).ne']
  simp [hb.ne']

lemma lowK_eq (a : ℝ) (hv : 0 < v) : lowK a v = ratio a 0 v*v/sin (angle a 0 v) := by
  rw [lowK,dslope_of_ne _ hv.ne',slope_def_field,angle_start,arctan_zero,sin_zero,sub_zero,sub_zero]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

lemma lowK_cont (ha : 0 < a) : ContinuousOn (lowK a) (Icc 0 (root a 0)) := by
  have hb := bpos ha
  have hf : Continuous (dslope (fun u => sin (angle a 0 u)) 0) := by
    rw [← continuousOn_univ,continuousOn_dslope univ_mem]
    exact ⟨by unfold angle;fun_prop,(angle_der ha 0 0).sin.differentiableAt⟩
  apply ContinuousOn.div (fun x _ => (ratio_der ha 0 x).continuousAt.continuousWithinAt)
    hf.continuousOn
  intro x hx
  rcases hx.1.eq_or_lt with h|h
  · rw [← h,dslope_same,(angle_der ha 0 0).sin.deriv,angle_start]
    simp [hb.ne']
  · rw [dslope_of_ne _ h.ne',slope_def_field,angle_start,arctan_zero,sin_zero,sub_zero,sub_zero]
    exact (div_pos (low_sin ha h hx.2) h).ne'

def lowK' (a v : ℝ) := ratio a 0 v*(b a/(b a+v^2))*
  (sin (angle a 0 v)-v*cos (angle a 0 v))/sin (angle a 0 v)^2

lemma lowK'_pos (ha : 0 < a) (hv : 0 < v) (hl : v ≤ root a 0) : 0 < lowK' a v :=
  div_pos (mul_pos (mul_pos (ratio_pos ha _ _) (div_pos (bpos ha)
    (add_pos_of_pos_of_nonneg (bpos ha) (sq_nonneg _)))) (sub_pos.mpr (low_angle1 ha hv hl)))
    (pow_pos (low_sin ha hv hl) _)

lemma lowK_der (ha : 0 < a) (hv : 0 < v) (hl : v ≤ root a 0) :
    HasDerivAt (lowK a) (lowK' a v) v := by
  have hb := bpos ha
  have hs := low_sin ha hv hl
  have hd := ((ratio_der ha 0 v).mul (hasDerivAt_id' v)).div (angle_der ha 0 v).sin hs.ne'
  have hh : HasDerivAt (fun x => ratio a 0 x*x/sin (angle a 0 x)) (lowK' a v) v := by
    convert hd using 1 <;> try rfl
    simp only [lowK',Pi.mul_apply]
    field_simp
    ring
  apply hh.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hv] with x hx
  exact lowK_eq a hx

lemma lowD_start (ha : 0 < a) : lowD a 0 = 0 := by rw [lowD,lowK_at_zero ha];ring
lemma lowD_end (ha : 0 < a) : lowD a (root a 0) = critical a 0 := by
  have hv := root_pos ha (le_refl (0:ℝ))
  have hm := Mpos (2*root a 0)
  rw [lowD,lowK_eq _ hv,critical,root_angle ha le_rfl,add_zero,sin_arctan,Mzero,rho]
  change 2*(ratio a 0 (root a 0)*root a 0/(2*root a 0/M (2*root a 0)))-2=_
  field_simp

lemma lowD_cont (ha : 0 < a) : ContinuousOn (lowD a) (Icc 0 (root a 0)) :=
  (continuousOn_const.mul (lowK_cont ha)).sub continuousOn_const

lemma lowD_der (ha : 0 < a) (hv : 0 < v) (hl : v ≤ root a 0) :
    HasDerivAt (lowD a) (2*lowK' a v) v := ((lowK_der ha hv hl).const_mul 2).sub_const 2

theorem lowD_mono (ha : 0 < a) : StrictMonoOn (lowD a) (Icc 0 (root a 0)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (lowD_cont ha) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(lowD_der ha hx.1 hx.2.le).deriv]
  exact mul_pos (by norm_num) (lowK'_pos ha hx.1 hx.2.le)

lemma lowD_pos (ha : 0 < a) (hv : 0 < v) (hl : v ≤ root a 0) : 0 < lowD a v := by
  have hh := lowD_mono ha (left_mem_Icc.mpr (root_pos ha le_rfl).le) ⟨hv.le,hl⟩ hv
  rwa [lowD_start ha] at hh

lemma critical_zero_pos (ha : 0 < a) : 0 < critical a 0 := by
  rw [← lowD_end ha]
  exact lowD_pos ha (root_pos ha le_rfl) le_rfl

lemma lowR_cont (ha : 0 < a) : ContinuousOn (lowR a) (Icc 0 (root a 0)) := by
  have h1 := lowK_cont ha
  have h2 : Continuous (ratio a 0) := continuous_iff_continuousAt.mpr
    (fun x => (ratio_der ha _ x).continuousAt)
  have h3 : Continuous (angle a 0) := by unfold angle;fun_prop
  unfold lowR lowP
  fun_prop

lemma lowR_start (ha : 0 < a) : lowR a 0 = 1/(1+a) := by
  rw [lowR,lowP,lowK_at_zero ha,angle_start,arctan_zero,cos_zero,ratio,
    div_self (radius_pos ha _).ne']
  ring

lemma lowR_end (ha : 0 < a) : lowR a (root a 0) = rho a 0 := by
  have hd := lowD_end ha
  have ht := critical_eq a 0
  rw [← hd,lowD,add_sub_cancel,Mzero,mul_one,add_zero] at ht
  have hm := Mpos (2*root a 0)
  rw [lowR,lowP,root_angle ha le_rfl,add_zero,cos_arctan]
  change (rho a 0 + a*(2*(rho a 0-lowK a (root a 0)*(1/M (2*root a 0)))))/(1+a) = rho a 0
  field_simp
  linarith only [congrArg (fun x => a*x) ht]

lemma lowR_der (ha : 0 < a) (hv : 0 < v) (hl : v ≤ root a 0) :
    HasDerivAt (lowR a) (-(a/(1+a))*cos (angle a 0 v)*(2*lowK' a v)) v := by
  have h1 := ratio_der ha 0 v
  have h2 := (lowK_der ha hv hl).mul (angle_der ha 0 v).cos
  have hs := low_sin ha hv hl
  have hb := bpos ha
  have he : 2*a*b a = 1+2*a := by unfold b A;field_simp;ring
  convert (h1.add (((h1.sub h2).const_mul 2).const_mul a)).div_const (1+a) using 1 <;> try rfl
  rw [lowK_eq a hv]
  field_simp
  linear_combination -ratio a 0 v*v*he

lemma lowP_range (ha : 0 < a) (hv : 0 < v) (hl : v ≤ root a 0) :
    0 < lowP a v ∧ lowP a v ≤ ratio a 0 v := by
  have h₁ := low_angle1 ha hv hl
  have h₂ := low_angle2 ha hv hl
  have hs := low_sin ha hv hl
  have hρ := ratio_pos ha 0 v
  rw [lowP,lowK_eq a hv]
  constructor <;> field_simp <;>
    linarith only [h₁,h₂,mul_lt_mul_of_pos_left h₁ hρ,mul_le_mul_of_nonneg_left h₂ hρ.le]

theorem low_pattern (ha : 0 < a) (hv : 0 < v) (hl : v ≤ root a 0) :
    Nonempty (Pattern a (lowD a v) (lowR a v)) := by
  have hh := lowD_mono ha |>.monotoneOn ⟨hv.le,hl⟩ (right_mem_Icc.mpr (hv.le.trans hl)) hl
  rw [lowD_end ha] at hh
  have hb := lowP_range ha hv hl
  let δ := (ratio a 0 v-lowP a v)/(1+a)
  have hd : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hb.2) (by positivity)
  refine ⟨⟨ha,(lowD_pos ha hv hl).le,hh.trans (critical_lt_one ha le_rfl).le,0,v,
    ratio a 0 v,lowP a v,δ,le_rfl,hv,ratio_pos ha _ _,ratio_lt ha le_rfl hv,
    ratio_circle ha _ _,(alpha_range ha hv hl).2,hb.1,hd,?_,?_,zero_mul _,?_,?_⟩⟩
  · unfold lowR δ
    field_simp
    ring
  · unfold lowR δ
    field_simp
    ring
  · rw [lowD,add_sub_cancel,lowP,Mzero]
    ring
  · rw [lowD,add_sub_cancel,Mzero,lowK_eq a hv]
    have hs := low_sin ha hv hl
    field_simp
    ring

lemma lowR_anti (ha : 0 < a) : StrictAntiOn (lowR a) (Icc 0 (root a 0)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (lowR_cont ha)
  intro v hv
  rw [interior_Icc] at hv
  rw [(lowR_der ha hv.1 hv.2.le).deriv]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (low_cos ha hv.1 hv.2.le))
    (mul_pos (by norm_num) (lowK'_pos ha hv.1 hv.2.le))

lemma low_strict_gap (ha : 0 < a) (hv : 0 < v) (hl : v ≤ root a 0) :
    1-a/(1+a)*(1+lowD a v) < lowR a v := by
  let f x := lowR a x + a/(1+a)*(1+lowD a x)
  have h : StrictMonoOn f (Icc 0 (root a 0)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (lowR_cont ha).add (continuousOn_const.mul (continuousOn_const.add (lowD_cont ha)))
    intro x hx
    rw [interior_Icc] at hx
    have hd := (lowR_der ha hx.1 hx.2.le).add
      (((lowD_der ha hx.1 hx.2.le).const_add 1).const_mul (a/(1+a)))
    have hc := cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ))
      (by linarith [(alpha_range ha hx.1 hx.2.le).2,pi_pos]) (alpha_range ha hx.1 hx.2.le).1
    rw [cos_zero] at hc
    unfold f
    rw [show (fun x => lowR a x+a/(1+a)*(1+lowD a x)) =
      lowR a+(fun x => a/(1+a)*(1+lowD a x)) by rfl,hd.deriv]
    linarith only [mul_pos (mul_pos (div_pos ha (by positivity : 0 < 1+a))
      (sub_pos.mpr hc)) (lowK'_pos ha hx.1 hx.2.le)]
  have h0 : f 0 = 1 := by unfold f;rw [lowR_start ha,lowD_start ha];field_simp;ring
  have hh := h (left_mem_Icc.mpr (hv.le.trans hl)) ⟨hv.le,hl⟩ hv
  rw [h0] at hh
  exact sub_lt_iff_lt_add.mpr hh

theorem solve_low (ha : 0 < a) {d : ℝ} (hd : 0 < d) (hd' : d ≤ critical a 0) :
    ∃! v : ℝ, v ∈ Ioc 0 (root a 0) ∧ lowD a v = d := by
  have hv := (root_pos ha (le_refl (0:ℝ))).le
  obtain ⟨v,h,hv'⟩ := intermediate_value_Icc hv (lowD_cont ha)
    (show d ∈ Icc _ _ by rw [lowD_start ha,lowD_end ha];exact ⟨hd.le,hd'⟩)
  have hp := lt_of_le_of_ne h.1 (by intro he;rw [← he,lowD_start ha] at hv';exact hd.ne hv')
  refine ⟨v,⟨⟨hp,h.2⟩,hv'⟩,?_⟩
  rintro x ⟨hx,hx'⟩
  exact (lowD_mono ha).injOn (Ioc_subset_Icc_self hx) h (hx'.trans hv'.symm)

#print axioms low_pattern
#print axioms solve_low
end PL01
