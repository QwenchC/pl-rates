import Papers.ContactMotion
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

namespace Seed
variable (B : Seed p ℓ β L)
open Fan (Motion)
variable (hk : 0<k) (he : (1-p)*k^2=p-ℓ)

open Fan.Motion

include hk he in
lemma vertical (t : ℝ) : (1-p)*k*t=((B.path t).w-ℓ*(B.path t).y)/k := by
  have h := B.path_time t
  rw [Node.time,div_eq_iff (sub_pos.mpr B.run.gap).ne'] at h
  rw [eq_div_iff hk.ne']
  linear_combination t*he-h

lemma vertical_grad (t : ℝ) :
    ℓ*(B.motion hk he).U t+(1-p)*k*t=(B.path t).w/k := by
  rw [B.my,B.vertical hk he]
  ring

lemma bias (t : ℝ) : (B.motion hk he).bias t=(B.path t).fee p ℓ k := by
  rw [Fan.Motion.bias,norm2,Fan.Motion.quad,Fan.Motion.lift]
  simp [Fan.Motion.grad,Fan.Motion.center]
  rw [B.vertical_grad hk he t,B.mx,B.my,B.vertical hk he]
  change _ + ((B.path t).Z*(B.path t).x + _)-(((B.path t).x+(B.path t).Z)^2+_)/_=_
  rw [show (B.path t).x+(B.path t).Z=(B.path t).a*(B.path t).w by unfold Node.Z;ring]
  rfl

lemma some_R : ∃ t,(B.motion hk he).R t≠0 := by
  by_contra! hh
  have hd := (B.motion hk he).dr B.A B.ap.ne'
  have e : (B.motion hk he).angle B.A= -B.z := by
    change (B.path B.A).a=_
    rw [B.at_start];rfl
  rw [e,show (B.motion hk he).R=fun _ => 0 from funext hh] at hd
  exact (mul_ne_zero (neg_ne_zero.mpr (sub_pos.mpr B.run.hu).ne')
    (neg_ne_zero.mpr B.run.hz.ne')) (hd.unique (hasDerivAt_const _ _))
end Seed
end PL01.Family.PG.Transfer
