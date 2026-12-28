import Papers.QuartzFrame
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

lemma elliptic : Y.row.b^2=Y.row.x^2+Y.row.y^2 := H.ellipse
lemma node_pos : Y.node.Good Y.row.z := by
  have hb : 0<Y.row.B := sq_pos_of_pos H.eb
  have hs : Y.row.x^2<Y.row.b^2 := by rw [H.elliptic];exact lt_add_of_pos_right _ (sq_pos_of_pos H.ey)
  exact ⟨hb,hs,sub_pos.mp H.front,H.ez,H.K⟩
lemma base : Y.node.b=Y.row.b := Real.sqrt_sq H.eb.le
lemma side : Y.node.y=Y.row.y := by
  change √(Y.row.b^2-Y.row.x^2)=_
  rw [H.elliptic,add_sub_cancel_left,Real.sqrt_sq H.ey.le]
lemma cos : Y.node.o=Y.row.o := by rw [Node.o,H.side,H.base,H.o_rel]
lemma steep : Y.node.k=Y.row.k := by
  rw [Node.k,H.side,div_eq_iff H.ey.ne']
  change 1-Y.row.x=_
  linarith [H.k_rel]
lemma phase : Y.node.τ=Y.row.τ := by
  rw [Node.τ,H.cos,div_eq_iff (show Y.row.o≠0 from H.o.ne')]
  change 1-Y.row.x/Y.row.B=_
  linarith [H.tau_rel]
lemma left : Pattern.width Y.node.k=Y.row.W := by
  rw [H.steep]
  exact reach_eq one_pos H.pW (by rw [H.wleft];norm_num)
lemma right : Y.node.w Y.row.z=Y.row.w := by
  have h : 1/Y.node.w Y.row.z^2=1/Y.row.w^2 := H.node_pos.w2.trans H.wright.symm
  apply (sq_eq_sq₀ H.node_pos.w.le H.pw.le).mp
  simpa using congrArg (fun x : ℝ => 1/x) h
lemma leg : Y.node.l Y.row.z=Y.row.l := by
  apply (sq_eq_sq₀ H.node_pos.l.le H.el.le).mp
  rw [Node.l,lengthT_sq,H.t_sq]
  rfl
lemma outer : cornerLength Y.node.k Y.row.s=Y.row.L := by
  rw [H.steep,cornerLength,← H.radial,Real.sqrt_sq H.eL.le]

lemma frame : 1/Y.row.b^2+Y.row.τ^2=1+Y.row.k^2 := by
  have hb := H.eb
  have hy := H.ey
  have ho : 0<Y.row.o := H.o
  have hk : Y.row.k=(1-Y.row.x)/Y.row.y := by rw [eq_div_iff hy.ne'];linarith [H.k_rel]
  have ht : Y.row.τ=(1-Y.row.x/Y.row.b^2)/Y.row.o := by
    rw [eq_div_iff ho.ne'];exact (sub_eq_iff_eq_add'.mpr H.tau_rel.symm).symm
  rw [hk,ht,H.o_rel]
  field_simp
  linear_combination (norm:=ring) (Y.row.b^2-1)*H.elliptic
end Arc.Good

end PL01.Family.TwoQuery.Slate.Motion.High
