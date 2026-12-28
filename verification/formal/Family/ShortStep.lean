import Family.Short
/-! The transition between the two parameterizations and the short-arc step. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {v : ℝ}

lemma lowK_end (κ : Param) : lowK κ (root κ 0)=critK κ 0 := by
  have hv := root_pos κ (le_refl (0:ℝ))
  have ht := tau_pos κ (le_refl (0:ℝ))
  have hm := Mpos (tau κ 0)
  rw [lowK_eq _ hv,critK,root_angle κ le_rfl,sin_arctan,Mzero,rho]
  change ratio κ 0 (root κ 0)*root κ 0/(tau κ 0/M (tau κ 0))=_
  have ht' : κ.n*tau κ 0=root κ 0 := by rw [tau,target_mul,mul_zero,add_zero]
  field_simp
  linear_combination -ratio κ 0 (root κ 0)*ht'

lemma J_root (hm : κ.m=0) :
    J (root κ 0)*(1+(root κ 0)^2)=2*κ.a*root κ 0 := by
  have h := root_eq κ (le_refl (0:ℝ))
  have ha := κ.ha
  rw [F,ite_eq_left hm,show J 0=0 by simp [J],sub_zero,add_zero,sub_eq_zero] at h
  field_simp at h
  linarith only [h]

lemma lowD_start (κ : Param) : lowD κ 0 = 0 := by
  by_cases hm : κ.m=0
  · rw [lowD,ite_eq_left hm,dslope_same,(hasDerivAt_arctan 0).deriv]
    norm_num
  rw [lowD,ite_eq_right hm,lowK_at_zero κ,sub_self,zero_div]

lemma lowD_end (κ : Param) : lowD κ (root κ 0) = critical κ 0 := by
  have hv := root_pos κ (le_refl (0:ℝ))
  have ha := κ.ha
  by_cases hm : κ.m=0
  · have h := J_root hm
    rw [J,sub_mul,div_mul_cancel₀ _ (by positivity)] at h
    rw [lowD_convex hm hv,critical,ite_eq_left hm,convexD]
    norm_num
    field_simp
    linarith only [h]
  rw [lowD,ite_eq_right hm,critical,ite_eq_right hm,lowK_end]

lemma lowP_end (κ : Param) : lowP κ (root κ 0)=rho κ 0 := by
  have hv := root_pos κ (le_refl (0:ℝ))
  have ha := κ.ha
  by_cases hm : κ.m=0
  · have hp := Mpos (root κ 0)
    rw [lowP_convex hm hv,rho_convex hm,Mzero]
    field_simp
    rw [Msq]
    linarith only [J_root hm]
  apply mul_left_cancel₀ hm
  rw [lowP_mul κ hv,lowK_end,critK,Mzero,root_angle κ le_rfl,cos_arctan]
  change rho κ 0-κ.n*rho κ 0*M (tau κ 0)/1*(1/M (tau κ 0))=_
  have := Mpos (tau κ 0)
  field_simp
  unfold Param.n
  ring

lemma lowD_cont (κ : Param) : ContinuousOn (lowD κ) (Icc 0 (root κ 0)) := by
  have hh : Continuous (dslope arctan 0) := by
    rw [← continuousOn_univ,continuousOn_dslope univ_mem]
    exact ⟨continuous_arctan.continuousOn,(hasDerivAt_arctan 0).differentiableAt⟩
  unfold lowD
  by_cases hm : κ.m=0
  · simp only [ite_eq_left hm]
    exact (continuous_const.sub hh |>.div_const _).continuousOn
  simp only [ite_eq_right hm]
  exact ((lowK_cont κ).sub continuousOn_const).div_const _

def lowD' (κ : Param) (v : ℝ) := if κ.m=0 then J v/(2*κ.a*v^2) else lowK' κ v/κ.m

lemma lowD'_pos (κ : Param) (hv : 0 < v) (hl : v ≤ root κ 0) : 0 < lowD' κ v := by
  have ha := κ.ha
  have hb := κ.bpos
  have hs := low_sin κ hv hl
  have hr := ratio_pos κ 0 v
  by_cases hm : κ.m=0
  · rw [lowD',ite_eq_left hm]
    exact div_pos (J_pos hv) (by positivity)
  rw [lowD',ite_eq_right hm]
  have h := mul_pos (show 0 < ratio κ 0 v*(κ.b/(κ.b+v^2))/sin (angle κ 0 v)^2 by positivity)
    (low_angle1 hm hv hl)
  refine h.trans_eq ?_
  unfold lowK'
  field_simp

lemma lowD_der (κ : Param) (hv : 0 < v) (hl : v ≤ root κ 0) :
    HasDerivAt (lowD κ) (lowD' κ v) v := by
  by_cases hm : κ.m=0
  · have ha := κ.ha
    have h : HasDerivAt (fun x => (1-arctan x/x)/(2*κ.a)) (lowD' κ v) v := by
      convert (((hasDerivAt_arctan v).div (hasDerivAt_id' v) hv.ne').const_sub 1).div_const
        (2*κ.a) using 1 <;> try rfl
      rw [lowD',ite_eq_left hm,J]
      field_simp
      ring
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hv] with x hx
    exact lowD_convex hm hx
  unfold lowD lowD'
  simp only [ite_eq_right hm]
  exact ((lowK_der κ hv hl).sub_const 1).div_const κ.m

theorem lowD_mono (κ : Param) : StrictMonoOn (lowD κ) (Icc 0 (root κ 0)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (lowD_cont κ) ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(lowD_der κ hx.1 hx.2.le).deriv]
  exact lowD'_pos κ hx.1 hx.2.le

lemma lowD_pos (κ : Param) (hv : 0 < v) (hl : v ≤ root κ 0) : 0 < lowD κ v := by
  have hh := lowD_mono κ (left_mem_Icc.mpr (root_pos κ le_rfl).le) ⟨hv.le,hl⟩ hv
  rwa [lowD_start κ] at hh

lemma critical_zero_pos (κ : Param) : 0 < critical κ 0 := by
  rw [← lowD_end κ]
  exact lowD_pos κ (root_pos κ le_rfl) le_rfl

lemma critical_pos (κ : Param) {z : ℝ} (hz : 0 ≤ z) : 0 < critical κ z :=
  (critical_zero_pos κ).trans_le ((critical_mono κ).monotoneOn (le_refl (0:ℝ)) hz hz)

lemma critical_lt_one (κ : Param) {z : ℝ} (hz : 0 ≤ z) : critical κ z < 1 :=
  (critical_lt κ hz).trans (boundary_lt κ)

theorem critical_case (κ : Param) {z : ℝ} (hz : 0 ≤ z) :
    Nonempty (Pattern κ (critical κ z) (rho κ z)) :=
  critical_pattern κ hz (critical_pos κ hz).le (critical_lt_one κ hz).le

#print axioms critical_case
end PL01.Family
