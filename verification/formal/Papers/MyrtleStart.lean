import Papers.MyrtleData
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {P : Sample Y} {s t u v : ℝ}

namespace Raw
lemma pair_eq {b h k : ℝ} (hb : 0<b) : pair b h k=m₁ b h k := by
  rw [pair,m₁,reach_sq hb,reach_sq hb];ring
lemma a_eq (Y : Alpha.Data) : a Y=Y.e^2 := (sq Y.e).symm
lemma R_eq (Y : Alpha.Data) : R2 Y=Y.R2 := by rw [R2,Alpha.Data.R2,a];ring
lemma alpha_eq (Y : Alpha.Data) : alpha Y=Y.alpha := by rw [alpha,R_eq];rfl

variable (H : Y.Good)
include H
lemma loss_eq : loss Y=Y.J2 := by
  have hb := H.b
  have hl := H.l0
  have ha := H.beta
  rw [loss,compressed_sag hb (by positivity)]
  exact H.J2
lemma q_eq : q Y=Y.q := by rw [q,loss_eq H,Alpha.Data.q];ring
lemma hpos : 0<a Y := mul_pos H.pos H.pos
lemma qpos (h : (Y.row off).Root) : 0<q Y := by
  have he : 0<(Y.row off).q := by
    have hv := h.stationary.third_bounds.1
    have ha := h.pos
    change 0<(Y.row off).q-(Y.row off).a*(Y.row off).z^2 at hv
    linarith [mul_nonneg ha.le (sq_nonneg (Y.row off).z)]
  rw [q_eq H]
  exact he
end Raw

namespace Sample
structure Proper (P : Sample Y) : Prop where
  good : P.node.Good Y.z
  bound : P.x≤P.B
  top : 0<P.t
  length : P.l=P.node.l Y.z
  end_sq : P.r2=P.node.r2
  scale : P.S=P.node.S (Y.row false)
  price : P.fee=P.node.J₂ Y.z
  fixed : P.node.before (Y.row false)
end Sample

end PL01.Family.TwoQuery.Slate.Motion
