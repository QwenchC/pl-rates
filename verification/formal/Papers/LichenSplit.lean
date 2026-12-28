import Papers.LichenDilation
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ h x y u s t c K J : ℝ}
namespace Profile
variable {r : Profile N}
namespace Good
variable (v : r.Good)
include v

lemma aim (i : Ix N) : r.dir i=r.tangent i+r.spin*(r.B.v i-r.tangent i*r.B.t) := by
  have hs := v.segment.axis
  unfold dir tangent spin aimed bend freq
  rw [Real.sq_sqrt (div_nonneg hs.wt.le hs.dn.le)]
  field_simp [hs.dn.ne']
  unfold denom
  ring

lemma variation (i : Ix N) (x : ℝ) :
    (r.step x).v i=r.tangent i*(r.step x).t+(r.B.v i-r.tangent i*r.B.t)*r.dial x := by
  change rot r.δ r.axis (r.B.v i) (r.dir i) x =
    r.tangent i*rot r.δ r.axis r.B.t 1 x+
    (r.B.v i-r.tangent i*r.B.t)*rot r.δ r.axis 1 r.spin x
  rw [v.aim]
  unfold rot
  ring

lemma pieces (i : Ix N) (hx : x ∈ Icc (0:ℝ) r.h) :
    r.leg x i=r.tangent i*v.pair.right x+(r.B.v i-r.tangent i*r.B.t)*v.pair.left x := by
  let a := r.tangent i
  let b := r.B.v i-r.tangent i*r.B.t
  let f := fun t => (r.step t).path i-(a*r.W t+b*r.Z t)
  have he : f r.h=f x := by
    apply still hx.2
    intro y _
    have hd : HasDerivAt (fun z => (r.step z).path i) ((r.step y).v i*r.dial y) y :=
      Saddle.path_d v.dp v.segment.axis i y
    have hh := hd.sub (((v.W_d y).const_mul a).add ((v.Z_d y).const_mul b))
    have hz : (r.step y).v i*r.dial y-(a*((r.step y).t*r.dial y)+b*r.dial y^2)=0 := by
      rw [v.variation i y]
      unfold a b
      ring
    rwa [hz] at hh
  change (r.step r.h).path i-(r.step x).path i=a*(r.W r.h-r.W x)+b*(r.Z r.h-r.Z x)
  unfold f at he
  linarith only [he]

lemma sum_two (f : Ix N → ℝ) :
    ∑ i,r.tangent i*f i=r.a*f r.p+r.b*f r.q := by
  have hd : ∀ i ∈ r.Iᶜ,r.tangent i*f i=0 := fun i hi => by
    rw [tangent,v.segment.axis.reg.absent (Finset.mem_compl.mp hi),zero_mul]
  rw [←Finset.sum_add_sum_compl r.I,Finset.sum_eq_zero hd,add_zero,
    v.tail,Finset.sum_insert (by simpa only [Finset.mem_singleton] using v.kp.ne),
    Finset.sum_singleton]
  rfl

lemma combine (f : Ix N → ℝ) (hx : x ∈ Icc (0:ℝ) r.h) :
    ∑ i,r.leg x i*f i=
      v.pair.right x*(r.a*f r.p+r.b*f r.q)+
      v.pair.left x*(∑ i,(r.B.v i-r.tangent i*r.B.t)*f i) := by
  rw [←v.sum_two f,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [v.pieces i hx]
  ring
end Good
end Profile

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
