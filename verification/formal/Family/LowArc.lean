import Family.ShortStep
/-! Sharpness and slope on the initial middle interval. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {v : ℝ}

lemma lowR_cont (κ : Param) : ContinuousOn (lowR κ) (Icc 0 (root κ 0)) := by
  have h1 := lowK_cont κ
  have h2 : Continuous (ratio κ 0) := continuous_iff_continuousAt.mpr
    (fun x => (ratio_der κ _ x).continuousAt)
  have h3 : Continuous (angle κ 0) := by unfold angle;fun_prop
  have h4 : Continuous (dslope J 0) := by
    rw [← continuousOn_univ,continuousOn_dslope univ_mem]
    exact ⟨fun x _ => (J_der x).continuousAt.continuousWithinAt,(J_der 0).differentiableAt⟩
  have hh : ContinuousOn (lowP κ) (Icc 0 (root κ 0)) := by
    unfold lowP
    by_cases hm : κ.m=0
    · simp only [ite_eq_left hm]
      exact ((show Continuous M by unfold M;fun_prop).mul h4 |>.div_const _).continuousOn
    simp only [ite_eq_right hm]
    exact (h2.continuousOn.sub (h1.mul (Real.continuous_cos.comp h3).continuousOn)).div_const _
  exact (h2.continuousOn.add (continuousOn_const.mul hh)).div_const _

lemma lowR_start (κ : Param) : lowR κ 0 = 1/(1+κ.a) := by
  rw [lowR,lowP,dslope_same,(J_der 0).deriv,lowK_at_zero κ,angle_start,arctan_zero,cos_zero,ratio,
    div_self (radius_pos κ _).ne']
  norm_num

lemma lowR_end (κ : Param) : lowR κ (root κ 0) = rho κ 0 := by
  have := κ.ha
  rw [lowR,lowP_end,rho]
  field_simp

lemma lowR_convex (hm : κ.m=0) (hv : 0 < v) :
    lowR κ v=(1/M v+M v*J v/(2*v))/(1+κ.a) := by
  have := κ.ha
  rw [lowR,lowP_convex hm hv,ratio_convex hm,Mzero]
  field_simp

lemma lowR_der (κ : Param) (hv : 0 < v) (hl : v ≤ root κ 0) :
    HasDerivAt (lowR κ) (-(κ.a/(1+κ.a))*cos (angle κ 0 v)*lowD' κ v) v := by
  have ha := κ.ha
  by_cases hm : κ.m=0
  · have hp := Mpos v
    have h1 := (hasDerivAt_const v (1:ℝ)).div (Mder v) hp.ne'
    have h2 := ((Mder v).mul (J_der v)).div ((hasDerivAt_id' v).const_mul 2) (by positivity)
    have hh : HasDerivAt (fun x => (1/M x+M x*J x/(2*x))/(1+κ.a))
        (-(κ.a/(1+κ.a))*cos (angle κ 0 v)*lowD' κ v) v := by
      convert (h1.add h2).div_const (1+κ.a) using 1 <;> try rfl
      rw [angle_convex hm,cos_arctan,lowD',ite_eq_left hm]
      change -(κ.a/(1+κ.a))*(1/M v)*(J v/(2*κ.a*v^2)) = _
      simp only [Pi.mul_apply,← Msq]
      field_simp
      simp only [Msq]
      ring_nf
      rw [show M v^4=(1+v^2)^2 by rw [← Msq,← pow_mul]]
      ring
    apply hh.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hv] with x hx
    exact lowR_convex hm hx
  have h1 := ratio_der κ 0 v
  have h2 := (lowK_der κ hv hl).mul (angle_der κ 0 v).cos
  have hs := low_sin κ hv hl
  have hb := κ.bpos
  unfold lowR lowP
  simp only [ite_eq_right hm]
  convert (h1.add (((h1.sub h2).div_const κ.m).const_mul κ.a)).div_const (1+κ.a) using 1 <;> try rfl
  rw [lowD',ite_eq_right hm,lowK_eq κ hv]
  field_simp
  linear_combination -ratio κ 0 v*v*κ.brel

theorem low_pattern (κ : Param) (hv : 0 < v) (hl : v ≤ root κ 0) :
    Nonempty (Pattern κ (lowD κ v) (lowR κ v)) := by
  have ha := κ.ha
  have hh := lowD_mono κ |>.monotoneOn ⟨hv.le,hl⟩ (right_mem_Icc.mpr (hv.le.trans hl)) hl
  rw [lowD_end κ] at hh
  have hb := lowP_range κ hv hl
  let δ := (ratio κ 0 v-lowP κ v)/(1+κ.a)
  have hd : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hb.2) (by positivity)
  refine ⟨⟨ha,(lowD_pos κ hv hl).le,hh.trans (critical_lt_one κ le_rfl).le,0,v,
    ratio κ 0 v,lowP κ v,δ,le_rfl,hv,ratio_pos κ _ _,ratio_lt κ le_rfl hv,
    ratio_circle κ _ _,(alpha_range κ hv hl).2,hb.1,hd,?_,?_,zero_mul _,?_,?_,?_,?_⟩⟩
  · unfold lowR δ
    field_simp
    ring
  · unfold lowR δ
    field_simp
    ring
  · rw [lowK_start κ hv,Mzero,lowP_mul κ hv]
    ring
  · rw [lowK_start κ hv,Mzero,lowK_eq κ hv]
    have hs := low_sin κ hv hl
    field_simp
    ring
  · intro hm
    rw [lowD_convex hm hv,lowP_convex hm hv,ratio_convex hm,Mzero,cos_arctan,zero_mul,
      zero_mul,add_zero,J]
    change -(1-(1/M v)^2)/(2*κ.a*1)+_ = -(M v*_/ (2*κ.a*v))*(1/M v)
    have := Mpos v
    rw [← Msq]
    field_simp
    ring
  · intro hm
    rw [lowP_convex hm hv,Mzero,sin_arctan,zero_mul,zero_mul,add_zero,show J 0=0 by simp [J],sub_zero]
    change 1*J v/(2*κ.a) = M v*J v/(2*κ.a*v)*(v/M v)
    have := Mpos v
    field_simp

lemma lowR_anti (κ : Param) : StrictAntiOn (lowR κ) (Icc 0 (root κ 0)) := by
  have ha := κ.ha
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (lowR_cont κ)
  intro v hv
  rw [interior_Icc] at hv
  rw [(lowR_der κ hv.1 hv.2.le).deriv]
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (low_cos κ hv.1 hv.2.le))
    (lowD'_pos κ hv.1 hv.2.le)

lemma low_strict_gap (κ : Param) (hv : 0 < v) (hl : v ≤ root κ 0) :
    1-κ.a/(1+κ.a)*(1+lowD κ v) < lowR κ v := by
  have ha := κ.ha
  let f x := lowR κ x + κ.a/(1+κ.a)*(1+lowD κ x)
  have h : StrictMonoOn f (Icc 0 (root κ 0)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact (lowR_cont κ).add (continuousOn_const.mul (continuousOn_const.add (lowD_cont κ)))
    intro x hx
    rw [interior_Icc] at hx
    have hd := (lowR_der κ hx.1 hx.2.le).add
      (((lowD_der κ hx.1 hx.2.le).const_add 1).const_mul (κ.a/(1+κ.a)))
    have hc := cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ))
      (by linarith [(alpha_range κ hx.1 hx.2.le).2,pi_pos]) (alpha_range κ hx.1 hx.2.le).1
    rw [cos_zero] at hc
    unfold f
    rw [show (fun x => lowR κ x+κ.a/(1+κ.a)*(1+lowD κ x)) =
      lowR κ+(fun x => κ.a/(1+κ.a)*(1+lowD κ x)) by rfl,hd.deriv]
    linarith only [mul_pos (mul_pos (div_pos ha (by positivity : 0 < 1+κ.a))
      (sub_pos.mpr hc)) (lowD'_pos κ hx.1 hx.2.le)]
  have h0 : f 0 = 1 := by unfold f;rw [lowR_start κ,lowD_start κ];field_simp;ring
  have hh := h (left_mem_Icc.mpr (hv.le.trans hl)) ⟨hv.le,hl⟩ hv
  rw [h0] at hh
  exact sub_lt_iff_lt_add.mpr hh

theorem solve_low (κ : Param) {d : ℝ} (hd : 0 < d) (hd' : d ≤ critical κ 0) :
    ∃! v : ℝ, v ∈ Ioc 0 (root κ 0) ∧ lowD κ v = d := by
  have hv := (root_pos κ (le_refl (0:ℝ))).le
  obtain ⟨v,h,hv'⟩ := intermediate_value_Icc hv (lowD_cont κ)
    (show d ∈ Icc _ _ by rw [lowD_start κ,lowD_end κ];exact ⟨hd.le,hd'⟩)
  have hp := lt_of_le_of_ne h.1 (by intro he;rw [← he,lowD_start κ] at hv';exact hd.ne hv')
  refine ⟨v,⟨⟨hp,h.2⟩,hv'⟩,?_⟩
  rintro x ⟨hx,hx'⟩
  exact (lowD_mono κ).injOn (Ioc_subset_Icc_self hx) h (hx'.trans hv'.symm)

#print axioms low_pattern
#print axioms solve_low
end PL01.Family
