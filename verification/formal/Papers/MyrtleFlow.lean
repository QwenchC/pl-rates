import Papers.MyrtleLegal
import Papers.MyrtleInitial
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
namespace LocalParam
variable {D : ℝ → LocalParam} {r : ℝ}

structure Regular (D : ℝ → LocalParam) (r : ℝ) : Prop where
  shift : DifferentiableAt ℝ (fun t => (D t).shift) r
  u : DifferentiableAt ℝ (fun t => (D t).u) r
  v : DifferentiableAt ℝ (fun t => (D t).v) r

def curve (Y : Alpha.Data) (D : ℝ → LocalParam) (t : ℝ) := (D t).point Y
namespace Regular
variable (H : Regular D r) (L : (D r).Legal Y)
include H

lemma x : DifferentiableAt ℝ (fun t => (D t).x Y) r := H.shift.const_sub _
include L
lemma angle : DifferentiableAt ℝ (fun t => (D t).angle) r := by
  have hu := H.u
  have hv := H.v
  have he := L.u_pos
  have hf := L.v_pos
  unfold LocalParam.angle Ratio.denom
  have h₁ := (hv.sub hu).div ((hv.mul hu).const_add 1)
    (show 1+(D r).v*(D r).u≠0 by positivity)
  exact ((Real.differentiableAt_arctan _).comp r h₁).add
    (hu.div ((hu.mul hu).const_add 1) (show 1+(D r).u*(D r).u≠0 by positivity))
lemma B : DifferentiableAt ℝ (fun t => (D t).B Y) r :=
  (H.v.const_mul _).div (H.angle L) L.den.ne'
lemma b : DifferentiableAt ℝ (fun t => ((D t).sample Y).b) r :=
  (H.B L).sqrt L.height.ne'
lemma β : DifferentiableAt ℝ (fun t => ((D t).sample Y).β) r :=
  H.u.div (H.b L) L.b_pos.ne'
lemma l : DifferentiableAt ℝ (fun t => ((D t).sample Y).l) r :=
  H.v.div (H.b L) L.b_pos.ne'
lemma arg : DifferentiableAt ℝ (fun t => ((D t).sample Y).l*((D t).sample Y).l-1/Y.C) r :=
  ((H.l L).mul (H.l L)).sub_const _
lemma t : DifferentiableAt ℝ (fun t => ((D t).sample Y).t) r := (H.arg L).sqrt L.rad.ne'
lemma flow : Flow (curve Y D) r :=
  ⟨H.x.continuousAt,(H.B L).continuousAt,(H.β L).continuousAt,(H.t L).continuousAt⟩

lemma near : ∀ᶠ t in 𝓝 r,(D t).Legal Y := by
  have hx : ContinuousAt (fun t => (D t).x Y) r := H.x.continuousAt
  have hb := (H.B L).continuousAt
  have hy := (hb.sub (hx.mul hx))
  filter_upwards [continuousAt_const.eventually_lt H.u.continuousAt L.u_pos,
    continuousAt_const.eventually_lt H.v.continuousAt L.v_pos,
    continuousAt_const.eventually_lt (H.angle L).continuousAt L.den,
    continuousAt_const.eventually_lt hb L.height,continuousAt_const.eventually_lt (H.arg L).continuousAt L.rad,
    hx.eventually_lt continuousAt_const L.room,hx.eventually_lt hb L.bound,
    continuousAt_const.eventually_lt hy L.side] with t a b c d e f g h
  exact ⟨a,b,c,d,e,f,g,h⟩
end Regular
end LocalParam

end PL01.Family.TwoQuery.Slate.Motion
