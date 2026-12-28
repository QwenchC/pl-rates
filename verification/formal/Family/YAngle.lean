import Family.YHead
/-! Existence of an exact angle match and a planar touching function. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w C η z a b d : ℝ} {F G : Smooth E} {x y : E}
/-- Two exact scalar equations in the original step and an effective critical coordinate. -/
structure Aligned (H : Interior p ℓ) (e h z : ℝ) : Prop where
  step : 1<h
  pos : 0<z
  span : offset p ℓ e h=critical (familyAt H e h) z
  turn : crossingCos (familyAt H e h) z=e

theorem aligned_exists (H : Interior p ℓ) (he : 0≤e) (he' : e<1) :
    ∃ h∈Icc 1 2, ∃ z∈Ioo 0 1, Aligned H e h z := by
  have ht := effective_track H he he'
  have hc := offset_cont H he he'
  have ha : offset p ℓ e 1≤critical (familyAt H e 1) 0 := by
    rw [offset_at_one (delay_shift H he he' le_rfl)]
    exact (critical_pos _ le_rfl).le
  have hb := (critical_lt_one (familyAt H e 2) zero_le_one).le.trans
    (offset_at_two (delay_shift H he he' one_le_two))
  obtain ⟨h,hh,z,hz,hd,hc'⟩ := cross ht hc one_le_two ha hb he
    (fun _ hh => head_sign H he he' hh.1)
  exact ⟨h,hh,z,hz,span_gt H he he' hh.1 hz.1.le hd,hz.1,hd,hc'⟩

theorem Aligned.touch {H : Interior p ℓ} (A : Aligned H e h z)
    (he : 0≤e) (he' : e<1) :
    ∃ (G : Smooth Plane) (x y : Plane), Touch G p ℓ h (h*e) (amplitude p ℓ h e)
      e (energyAt (param H) z) x y := by
  have ha := delay_shift H he he' A.step.le
  let K := familyAt H e h
  let D := canonical K A.pos.le
  have hu : Touch (D.finite axes 1) K.p K.lower (1+critical K z) 0
      (rho K z) (crossingCos K z) (energyAt K z)
      (D.iteratePt axes 0) (D.iteratePt axes 1) := face D
  have hp : K.p=tilt (delay p ℓ e h) p := by rw [show K=_ from familyAt_eq H ha,param_p]
  have hl : K.lower=tilt (delay p ℓ e h) ℓ := by rw [show K=_ from familyAt_eq H ha,param_lower]
  have hs : 1+critical K z=adjusted (delay p ℓ e h) h := by
    rw [show critical K z=offset p ℓ e h from A.span.symm,offset,add_sub_cancel]
  obtain ⟨hx,hy⟩ := span_data H he he' A.step.le A.pos.le A.span
  have hr : rho K z=amplitude p ℓ h e := hx.symm
  have ht : crossingCos K z=e := A.turn
  rw [hp,hl,hs,ht] at hu
  have hv := hu.pull H.valid ha
  have hw : delay p ℓ e h*rho K z=h*e := hy
  have hm : restore (delay p ℓ e h) (energyAt K z)=energyAt (param H) z := by
    rw [show K=_ from familyAt_eq H ha,restore_energy H ha]
  rwa [hw,hr,hm] at hv

end Relative
end PL01.Family
