import Papers.ContactCost
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}
variable {d e j : ℝ} {N : ℝ → Node}
namespace Jet
variable (H : Jet p ℓ N t d e j)
include H

lemma read (hp : 0<p) (hl : ℓ<1) (hk : 0<k) (he : (1-p)*k^2=p-ℓ) (i : Readout) :
    HasDerivAt (fun u => i.val p ℓ k (N u)) (i.vel p ℓ (N t)*d) t := by
  cases i
  · exact H.horiz
  · exact H.vert hl
  · exact H.mass hl
  exact H.fee hp hk he

lemma vel_cont (hl : ℓ<1) (i : Readout) :
    ContinuousAt (fun u => i.vel p ℓ (N u)) t := by
  have hr : ContinuousAt (fun u => (N u).r ℓ) t :=
    ((dv hl H.small).comp t H.da).continuousAt
  cases i
  · exact continuousAt_const.mul H.da.continuousAt
  · exact continuousAt_const.sub (continuousAt_const.mul
      ((H.da.continuousAt.pow 2).div (continuousAt_const.add hr)
        (show 1+V ℓ (N t).a≠0 by have := vp hl H.small;positivity)))
  · exact continuousAt_const.mul hr
  exact continuousAt_const.mul (H.dy.continuousAt.sub
    (H.da.continuousAt.mul H.dx.continuousAt))
end Jet
end PL01.Family.PG.Transfer
