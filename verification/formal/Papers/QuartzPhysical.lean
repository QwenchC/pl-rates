import Papers.QuartzPath
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
variable {Y : Arc}
namespace Arc.Good
variable (H : Y.Good)
include H

lemma end_r : Y.node.r2=Y.row.r2 := by
  rw [← H.node_pos.r2,Node.r,H.base]
  exact H.end₁
lemma middle : Y.node.S Y.row=Y.row.S := by
  rw [Node.S,H.end_r,← H.S_eq]
lemma east : Y.node.J₀ Y.row.z=Y.row.J₀ := by
  rw [Node.J₀,H.cos,H.right,H.phase,H.base,H.leg]
  rfl
lemma cost : Y.node.J₂ Y.row.z=Y.row.J₂ := by
  rw [Node.J₂,H.base,H.leg]
  rfl
lemma fee : pointFee Y.node.x Y.row.α Y.node.k Y.row.s=Y.row.F₀ := by
  rw [pointFee,H.outer]
  rfl
lemma bill : westFee Y.row.z Y.row.α Y.node.k Y.row.s=Y.row.F₂ := by
  rw [westFee,H.left,H.outer]
  rfl
lemma actual : Y.node.margin Y.row Y.row.s=Y.energy := by
  rw [Node.margin,Node.free,Node.d,H.east,H.middle,H.fee]
  rfl
lemma loss (S : Y.Series) {q : ℝ} (h : q=Y.node.r2/2-Y.node.J₂ Y.row.z) :
    Y.row.R2/2-q-westFee Y.row.z Y.row.α Y.node.k Y.row.s=Y.e^5*Y.Z*Y.balance := by
  rw [h,H.end_r,H.cost,H.bill,H.balanced S]
end Arc.Good

end PL01.Family.TwoQuery.Slate.Motion.High
