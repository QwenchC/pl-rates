import Family.YDelay
/-! At effective critical parameter zero, the cosine strictly exceeds the error. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w C η z a b d : ℝ} {F G : Smooth E} {x y : E}
lemma offset_at_one (ha : Shift (delay p ℓ e 1)) : offset p ℓ e 1=0 := by
  rw [offset,adjusted,div_self ha.gap.ne',sub_self]

lemma offset_at_two (ha : Shift (delay p ℓ e 2)) : 1≤offset p ℓ e 2 := by
  apply le_of_mul_le_mul_left _ ha.gap
  rw [offset,ha.right_sub,mul_one]
  linarith only [ha.nn]

lemma span_gt (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hh : 1≤h) (hz : 0≤z)
    (hd : offset p ℓ e h=critical (familyAt H e h) z) : 1<h := by
  apply hh.lt_of_ne
  intro hu
  rw [← hu,offset_at_one (delay_shift H he he' le_rfl)] at hd
  exact (critical_pos _ hz).ne hd

lemma span_data (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hh : 1≤h) (hz : 0≤z)
    (hd : offset p ℓ e h=critical (familyAt H e h) z) :
    amplitude p ℓ h e=rho (familyAt H e h) z ∧
      delay p ℓ e h*rho (familyAt H e h) z=h*e := by
  have hg := span_gt H he he' hh hz hd
  have ha := delay_shift H he he' hh
  have hi := ha.inside H
  have hw := delay_works H he he' hg
  have ht : adjusted (delay p ℓ e h) h=1+critical (familyAt H e h) z := by
    unfold offset at hd
    linarith only [hd]
  have hx : price p ℓ h (delay p ℓ e h)=(rho (familyAt H e h) z)^2 := by
    rw [price,rate_interior hi (zero_lt_one.trans (ha.hgt hg)),ht,familyAt_eq H ha,factor_crit _ hz]
  exact ⟨(sq_eq_sq₀ (amplitude_nn ..) (rho_pos _ _).le).mp
    ((sq_amplitude H.valid he h).trans ((ha.solves H.valid he hw).trans hx)),
    ha.amplitude hg he hw (rho_pos _ _).le hx⟩

lemma zero_product (κ : Param) :
    (1+κ.m*critical κ 0)*crossingCos κ 0=rho κ 0-κ.m*rho κ 0 := by
  have hx := (canonical κ (le_refl (0:ℝ))).coord₁
  change (1+κ.m*critical κ 0)*M 0*cos (angle κ 0 (root κ 0))=
    rho κ 0-κ.m*rho κ 0 at hx
  rw [Mzero,mul_one] at hx
  rw [crossingCos,arctan_zero,add_zero]
  exact hx

lemma head_sign (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hh : 1≤h)
    (hd : offset p ℓ e h=critical (familyAt H e h) 0) :
    e<crossingCos (familyAt H e h) 0 := by
  have ha := delay_shift H he he' hh
  let K := familyAt H e h
  let r := rho K 0
  have hr := span_data H he he' hh le_rfl hd
  have hn : e<r := lt_of_le_of_lt (le_mul_of_one_le_left he hh)
    ((error_lt H he he' hh).trans_eq hr.1)
  have hu : 0<1+K.m*critical K 0 := (critical_eq K 0).symm ▸ critK_pos K 0
  have hm : K.m=(1-delay p ℓ e h)*(param H).m := by
    unfold K;rw [familyAt_eq H ha,ha.scaled_m H]
  have hx : K.m*critical K 0=(param H).m*(h-1) := by
    rw [hm,mul_comm _ (param H).m,mul_assoc,← hd,offset,ha.right_sub]
  apply lt_of_mul_lt_mul_left _ hu.le
  rw [zero_product K,hx,hm]
  have hv := mul_pos (param H).npos (sub_pos.mpr hn)
  unfold Param.n at hv
  change _ < r-(1-delay p ℓ e h)*(param H).m*r
  have hw : delay p ℓ e h*r=h*e := hr.2
  linarith only [hv,congrArg (fun t => (param H).m*t) hw]

end Relative
end PL01.Family
