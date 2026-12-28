import Family.Gap
/-! I, §5. Strict increase of the tangent slope on both branches. -/
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Bend
variable {p ℓ z t x y r s : ℝ}


def lin (κ : Param) (v : ℝ) := -(κ.a/(1+κ.a))*cos (angle κ 0 v)
def ratioSlope (κ : Param) (z t : ℝ) := M z*(z*t-1)/(M t*Ycrit κ z)
def curved (κ : Param) (z : ℝ) := ratioSlope κ z (tau κ z)

lemma tau_rise (κ : Param) : StrictMonoOn (tau κ) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (tau_cont κ)
  intro z hz
  rw [interior_Ici,mem_Ioi] at hz
  have hd : HasDerivAt (tau κ)
      ((-Fz κ z (root κ z)/Fv κ z (root κ z) + κ.m * 1)/κ.n) z :=
    ((root_der κ hz).add ((hasDerivAt_id' z).const_mul κ.m)).div_const _
  rw [hd.deriv]
  apply div_pos _ κ.npos
  rw [mul_one,add_comm,← neg_lt_iff_pos_add',lt_div_iff₀ (Fv_pos κ hz.le)]
  have ha := κ.ha
  have hb := κ.bpos
  have hn := κ.npos
  have hy := den_pos κ z (root κ z)
  have ht : 0 ≤ z^2/(κ.a*(1+z^2)*(κ.b+z^2)) := by positivity
  unfold Fz
  rw [neg_div]
  by_cases h : κ.m=0
  · rw [h,neg_zero,zero_mul]
    linarith only [ht,div_pos hn hy]
  rw [Fv_eq h,neg_mul,mul_div_cancel₀ _ h]
  linarith only [ht,div_pos hb (show 0 < κ.b+(root κ z)^2 by positivity)]

lemma mcont : Continuous M := continuous_iff_continuousAt.mpr fun x => (Mder x).continuousAt

lemma ascend_t (κ : Param) (hz : 0 ≤ z) :
    StrictMonoOn (ratioSlope κ z) (Ici 0) := by
  have hM := Mpos z
  have hY := Ycrit_pos κ z
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · unfold ratioSlope
    exact ((continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const)).div
      (mcont.mul continuous_const) (fun y => (mul_pos (Mpos y) hY).ne')).continuousOn
  intro t ht
  rw [interior_Ici,mem_Ioi] at ht
  have hm := Mpos t
  have h := ((((hasDerivAt_id' t).const_mul z).sub_const 1).const_mul (M z)).fun_div
    ((Mder t).mul_const (Ycrit κ z)) (mul_pos hm hY).ne'
  change 0 < deriv (fun w => M z*(z*w-1)/(M w*Ycrit κ z)) t
  rw [h.deriv]
  apply div_pos _ (by positivity)
  field_simp
  linarith only [mul_pos (mul_pos (mul_pos hM hm) hY) (add_pos_of_nonneg_of_pos hz ht)]

set_option maxHeartbeats 450000 in
lemma ascend_z (κ : Param) (ht : 0 < t) :
    StrictMonoOn (fun w => ratioSlope κ w t) (Icc 0 t) := by
  have hm := Mpos t
  have ha := one_div_pos.mpr κ.ha
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · unfold ratioSlope
    exact ((mcont.mul ((continuous_id.mul continuous_const).sub continuous_const)).div
      (continuous_const.mul (show Continuous (Ycrit κ) by unfold Ycrit;fun_prop))
      (fun w => (mul_pos hm (Ycrit_pos κ w)).ne')).continuousOn
  intro z hz
  rw [interior_Icc] at hz
  have hp := hz.1
  have hM := Mpos z
  have hY := Ycrit_pos κ z
  have hd : HasDerivAt (Ycrit κ) (2*z) z := by
    convert ((hasDerivAt_id' z).pow 2).const_add (1+1/κ.a) using 1 <;> first | rfl | ring
  have h := ((Mder z).fun_mul (((hasDerivAt_id' z).mul_const t).sub_const 1)).fun_div
      (hd.const_mul (M t)) (mul_pos hm hY).ne'
  change 0 < deriv (fun w => M w*(w*t-1)/(M t*Ycrit κ w)) z
  rw [h.deriv]
  apply div_pos _ (by positivity)
  have hh : 0 < (t+z)*(1+z^2) + (t-z+2*t*z^2)*(1/κ.a) := by
    have := sub_pos.mpr hz.2
    positivity
  unfold Ycrit
  convert mul_pos (div_pos (mul_pos hM hm) (show 0 < 1+z^2 by positivity)) hh using 1
  field_simp
  ring

lemma curved_mono (κ : Param) : StrictMonoOn (curved κ) (Ici 0) := by
  intro x hx y hy h
  have tx := tau_pos κ hx
  have ty := tau_pos κ hy
  have gt := tau_gt κ hy
  exact (ascend_t κ hx tx.le ty.le (tau_rise κ hx hy h)).trans
    (ascend_z κ ty ⟨hx,(h.trans gt).le⟩ ⟨hy,gt.le⟩ h)

lemma curved_ratio (κ : Param) (z : ℝ) :
    rho' κ z = curved κ z*critical' κ z := by
  have h := Mpos z
  have h' := Mpos (tau κ z)
  have hy := Ycrit_pos κ z
  rw [rho',Xcrit_eq,critical',critK,curved,ratioSlope]
  field_simp

lemma lin_mono (κ : Param) : StrictMonoOn (lin κ) (Icc 0 (root κ 0)) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ angle κ 0 x := by simpa using (angle_mono κ 0).monotone hx.1
  have hy' := (alpha_range κ (hx.1.trans_lt hxy) hy.2).2
  have h := cos_lt_cos_of_nonneg_of_le_pi hx' (by linarith [pi_pos]) (angle_mono κ 0 hxy)
  exact mul_lt_mul_of_neg_left h (neg_neg_of_pos (div_pos κ.ha (by have := κ.ha;positivity)))

lemma joint (κ : Param) : lin κ (root κ 0) = curved κ 0 := by
  have ha := κ.ha
  have ht := Mpos (tau κ 0)
  rw [lin,root_angle κ le_rfl,cos_arctan,curved,ratioSlope,Mzero,Ycrit]
  field_simp
  unfold M
  ring
end PL01.Family.Bend
