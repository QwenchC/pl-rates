import Family.YFollow
/-! The continuous effective noiseless family selected by a relative-error problem. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w C η z a b d : ℝ} {F G : Smooth E} {x y : E}
def delay (p ℓ e h : ℝ) := h*e/amplitude p ℓ h e
def offset (p ℓ e h : ℝ) := adjusted (delay p ℓ e h) h-1

lemma error_lt (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hh : 1≤h) :
    h*e<amplitude p ℓ h e := by
  rcases hh.eq_or_lt with h0|h0
  · rw [← h0,amplitude,small_eq H.valid zero_le_one le_rfl he he'.le,
      sqrt_sq_eq_abs,left]
    apply lt_of_lt_of_le _ (le_abs_self _)
    linarith only [mul_pos (sub_pos.mpr he') (sub_pos.mpr H.hp')]
  have hx := benchmark_lower H.valid he h
  rw [← sq_amplitude H.valid he h] at hx
  have h1 := (right_pos h0 he).le.trans (le_max_right (left p h e) _)
  have hv := (sq_le_sq₀ h1 (amplitude_nn ..)).mp hx
  have h2 : h*e<right h e := by unfold right;linarith only [h0]
  exact (h2.trans_le (le_max_right _ _)).trans_le hv

lemma positive_amp (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hh : 1≤h) :
    0<amplitude p ℓ h e :=
  (mul_nonneg (zero_le_one.trans hh) he).trans_lt (error_lt H he he' hh)

lemma delay_shift (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hh : 1≤h) :
    Shift (delay p ℓ e h) := by
  have hx := positive_amp H he he' hh
  exact ⟨div_nonneg (mul_nonneg (zero_le_one.trans hh) he) hx.le,
    (div_lt_one hx).mpr (error_lt H he he' hh)⟩

lemma delay_works (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hh : 1<h) :
    weighted p ℓ h (delay p ℓ e h)=(h*e)^2 := by
  obtain ⟨α,ha,hw⟩ := effective H.valid hh he
  have hx := ha.amplitude hh he hw (amplitude_nn p ℓ h e)
    ((ha.solves H.valid he hw).symm.trans (sq_amplitude H.valid he h).symm)
  have ht : delay p ℓ e h=α := (div_eq_iff (positive_amp H he he' hh.le).ne').mpr hx.symm
  rwa [ht]

open scoped Classical in
def familyAt (H : Interior p ℓ) (e h : ℝ) :=
  if ha : Shift (delay p ℓ e h) then param (ha.inside H) else param H

lemma familyAt_eq (H : Interior p ℓ) (ha : Shift (delay p ℓ e h)) :
    familyAt H e h=param (ha.inside H) := by rw [familyAt,dite_eq_left ha]

lemma delay_cont (H : Interior p ℓ) (he : 0≤e) (he' : e<1) :
    ContinuousOn (delay p ℓ e) (Icc 1 2) :=
  (continuousOn_id.mul continuousOn_const).div (amplitude_continuous H.valid he).continuousOn
    fun _ hh => (positive_amp H he he' hh.1).ne'

lemma offset_cont (H : Interior p ℓ) (he : 0≤e) (he' : e<1) :
    ContinuousOn (offset p ℓ e) (Icc 1 2) := by
  have ha := delay_cont H he he'
  exact (((continuousOn_id.sub ha).div (continuousOn_const.sub ha)
    (fun _ hh => (delay_shift H he he' hh.1).gap.ne')).sub continuousOn_const)

theorem effective_track (H : Interior p ℓ) (he : 0≤e) (he' : e<1) :
    Track (familyAt H e) (Icc 1 2) := by
  have hb := (continuousOn_const (c:=1)).sub (delay_cont H he he')
  have hs (h : ℝ) (hh : h∈Icc 1 2) :
      (familyAt H e h).m=(1-delay p ℓ e h)*(param H).m := by
    have ha := delay_shift H he he' hh.1
    rw [familyAt_eq H ha,ha.scaled_m H]
  refine ⟨?_,(hb.mul continuousOn_const).congr hs,?_⟩
  · apply (hb.mul (continuousOn_const (c:=(param H).a))).congr
    intro h hh
    have ha := delay_shift H he he' hh.1
    simp only [familyAt_eq H ha,ha.scaled_a H];rfl
  by_cases hm : (param H).m=0
  · exact .inl fun h hh => by rw [hs h hh,hm,mul_zero]
  exact .inr fun h hh => by
    rw [hs h hh]
    exact mul_ne_zero (delay_shift H he he' hh.1).gap.ne' hm

end Relative
end PL01.Family
