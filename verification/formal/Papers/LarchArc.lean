import Papers.DirectBest
import Papers.EncloseExtras
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Direct.Decimal
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open PL01.Family.Bounds
variable {κ : Param} {p ℓ e h z v x y r l u w : ℝ}

namespace Roots
variable (H : Interior p ℓ) (he : 0≤e) (hu : e<1)
include he hu

lemma values (hz : 0≤z) :
    terminal H e z∈Ioc z (root (param H) z) ∧
    bill (param H) z e (terminal H e z)=0 ∧
    stepAt (param H) z (terminal H e z)=steps H e z ∧
    amplitude p ℓ (steps H e z) e=ratio (param H) z (terminal H e z) := by
  obtain ⟨ha,hb,hc⟩ := (site H he hu hz).spec he hu
  exact ⟨ha,hb,hc,((site H he hu hz).data he hu).2⟩

lemma check {a b : ℝ} (hz : 0≤z) (ha : z<a) (hab : a≤b)
    (hr : Family.F (param H) z b<0) (hl : bill (param H) z e a<0)
    (hb : 0<bill (param H) z e b) : terminal H e z∈Icc a b := by
  have h := lt_root_of_F _ hz hr
  obtain ⟨ht,heq,_⟩ := values H he hu hz
  have hm := bill_mono (param H) hz he
  rw [← heq] at hl hb
  exact ⟨(hm.lt_iff_lt ⟨ha,hab.trans h.le⟩ ht).mp hl |>.le,
    (hm.lt_iff_lt ht ⟨ha.trans_le hab,h.le⟩).mp hb |>.le⟩

lemma via (hz : 0≤z) :
    terminal H e z=√(((param H).b+z^2)/amplitude p ℓ (steps H e z) e^2-(param H).b) := by
  obtain ⟨ht,_,_,ha⟩ := values H he hu hz
  have hp := (param H).bpos
  rw [ha,ratio_sq,div_div_eq_mul_div,mul_div_cancel_left₀ _ (by positivity),add_sub_cancel_left,
    Real.sqrt_sq (hz.trans ht.1.le)]

theorem continuous_terminal : ContinuousOn (terminal H e) (Ici 0) := by
  have ha : ContinuousOn (fun z => amplitude p ℓ (steps H e z) e) (Ici 0) :=
    (amplitude_continuous H.valid he).comp_continuousOn (steps_continuous H he hu)
  have hh (z : ℝ) (hz : z∈Ici 0) : amplitude p ℓ (steps H e z) e^2≠0 := by
    rw [(values H he hu hz).2.2.2]
    exact (sq_pos_of_pos (ratio_pos ..)).ne'
  refine ContinuousOn.congr (f:=fun z => √(((param H).b+z^2)/amplitude p ℓ (steps H e z) e^2-
    (param H).b)) ?_ (fun z hz => via H he hu hz)
  exact (((continuousOn_const.add (continuousOn_id.pow 2)).div (ha.pow 2) hh).sub
    continuousOn_const).sqrt

theorem continuous_alignment : ContinuousOn (alignedCos H e) (Ici 0) := by
  have h := continuous_terminal H he hu
  unfold alignedCos angle
  fun_prop
end Roots

end PL01.Family.Relative.Direct.Decimal
