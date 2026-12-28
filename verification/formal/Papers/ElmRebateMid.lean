import Papers.ElmCosts
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
namespace Alpha.Data.Good
variable {Y : Data} (H : Y.Good)
include H

lemma cap_correction (hs : Y.s=0) (hk : Y.k≤Y.alpha) :
    (Y.row true).F₂≤Y.term181+Y.z*refund Y.W Y.R := by
  have hv : (Y.row false).R=Y.R := by
    have hr : (Y.row false).R^2=Y.R2 := (H.frame false).Rsq
    have hp : 0≤(Y.row false).R := (reach_pos one_pos _).le
    rw [Data.R,← hr,Real.sqrt_sq hp]
  have he : Pattern.reach 1 Y.k=Y.W := by apply reach_eq one_pos H.W;rw [H.left];norm_num
  have hh : Pattern.reach 1 Y.alpha=Y.R := hv
  have hc := refund_bound (k:=Y.κ) H.W H.z (sqrt_nonneg _) (H.cap_lt hk).le
    ((H.cap_end hk).trans hv)
  rw [H.cost₁,hs,H.L_start hs]
  change f₂ Y.z Y.W Y.κ Y.alpha Y.alpha≤_
  simpa [f₂,m₁,hh,he] using! hc
lemma reimburse (hs : Y.s=0) (hk : Y.k≤Y.alpha)
    (h : Y.z*refund Y.W Y.R≤Y.res1) :
    0≤(Y.row true).R2/2-(Y.row true).q-(Y.row true).F₂ := by
  have he := H.cap_correction hs hk
  change 0≤Y.R2/2-Y.q-_
  rw [H.margin_eq,← H.cost₁] at h
  linarith
end Alpha.Data.Good

end PL01.Family.TwoQuery.Slate
