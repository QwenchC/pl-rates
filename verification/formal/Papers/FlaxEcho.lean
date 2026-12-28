import Papers.FlaxMatrix
import Papers.OpalPlace0
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

structure Echo (Q : Chart) (Z : Alpha.Data) : Prop where
  good : Q.Root
  e : 0<Z.e
  a : Z.e^2=Q.a
  x : Z.x=Q.x
  B : Z.B=Q.B
  C : Z.C=Q.C
  S : Z.S=Q.S
  beta : Z.beta=Q.β
  gone : Q.j=0

namespace Echo
variable {Q : Chart} {Z : Alpha.Data} (H : Echo Q Z)
include H

lemma b : Z.b=Q.b := by rw [Alpha.Data.b,H.B,← H.good.b2,Real.sqrt_sq H.good.base.le]
lemma z : Z.z=Q.z := by rw [Alpha.Data.z,H.C,← H.good.z2,Real.sqrt_sq H.good.height.le]
lemma y : Z.y=Q.y := by
  rw [Alpha.Data.y,H.B,H.x,← sq,H.good.ellipse,add_sub_cancel_left,Real.sqrt_sq H.good.side.le]
lemma o : Z.o=Q.o := by rw [Alpha.Data.o,H.y,H.b,H.good.orient]
lemma k : Z.k=Q.k := by
  rw [Alpha.Data.k,H.x,H.y,div_eq_iff H.good.side.ne']
  linarith [H.good.cent]
lemma tau : Z.tau=Q.τ := by
  rw [Alpha.Data.tau,H.x,H.B,H.o,div_eq_iff H.good.front.ne']
  linarith [H.good.angle]
lemma W : Z.W=Q.W := by
  rw [Alpha.Data.W,H.k,← sq,← H.good.left,Real.sqrt_div zero_le_one,
    Real.sqrt_one,Real.sqrt_sq H.good.pW.le,one_div_one_div]
lemma w : Z.w=Q.w := by
  rw [Alpha.Data.w,H.B,H.C,← H.good.right,Real.sqrt_div zero_le_one,
    Real.sqrt_one,Real.sqrt_sq H.good.pw.le,one_div_one_div]
lemma r2 : Z.r2=Q.r2 := by
  rw [Alpha.Data.r2,H.B,H.beta,← sq,← H.good.small]
lemma R2 : Z.R2=Q.R2 := by
  rw [Alpha.Data.R2,H.r2,H.S,← sq,H.a,H.good.total]
  ring
lemma alpha : Z.alpha=Q.α := by
  rw [Alpha.Data.alpha,H.R2,H.good.large,one_div_one_div,add_sub_cancel_left,
    Real.sqrt_sq H.good.alpha.le]
lemma boundary : Q.x*Q.l*Q.β=Q.t*Q.o := by
  have h := H.good.level
  rw [H.gone,H.good.second] at h
  have ho := H.good.front
  have ht := H.good.tap
  field_simp at h
  rw [zero_mul,eq_comm,mul_eq_zero] at h
  linarith [h.resolve_left ho.ne']
end Echo

end PL01.Family.TwoQuery.Slate
