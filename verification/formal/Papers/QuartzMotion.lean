import Papers.QuartzOrigin
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
variable {Y : Upper.Data} {r : Bool} {a b t u v : ℝ}

lemma dDist (Y : Upper.Data) (r : Bool) :
    HasDerivAt (dist Y r) (shift Y r) 0 := by
  rw [show dist Y r=fun t => shift Y r*t from funext (dist_eq Y r)]
  simpa using (hasDerivAt_id' (0:ℝ)).const_mul (shift Y r)
lemma dLift (Y : Upper.Data) (r : Bool) (a : ℝ) :
    HasDerivAt (lift Y r a) (Y.e^2*shift Y r*a) 0 := by
  have hd := dDist Y r
  have hm := ((hd.mul ((hd.const_mul 3).const_add a)).const_add Y.V).const_mul (Y.e^2)
  have hz : dist Y r 0=0 := by simp [dist_eq]
  rw [mul_assoc]
  simpa only [Pi.mul_apply,hz,zero_mul,mul_zero,add_zero] using! hm
lemma dLoc (Y : Upper.Data) (r : Bool) :
    DifferentiableAt ℝ (loc Y r) 0 := ((dDist Y r).const_add _).differentiableAt
lemma flow (Y : Upper.Data) (r : Bool) (t : ℝ) : Flow (path Y r) t := by
  refine ⟨?_,continuousAt_const,continuousAt_const,continuousAt_const⟩
  change ContinuousAt (fun u => Y.e*Y.e*loc Y r u) _
  cases r <;> simp only [loc,dist_eq] <;> fun_prop

namespace Reference
variable (H : Y.Good)
include H
lemma linked (r : Bool) : Along Y.row (path Y r) :=
  ⟨path_zero _ _,(dLoc Y r).const_mul _,differentiableAt_const _,differentiableAt_const _,
    differentiableAt_const _,Eventually.of_forall (before H r)⟩
lemma near (r : Bool) (a : ℝ) : ∀ᶠ t in 𝓝 (0:ℝ),(fixed Y r a t).Good := by
  let A := fixed Y r a
  have h₀ : (fixed Y r a 0).Good := (fixed_zero Y r a).symm ▸ start_good H
  have hu : ContinuousAt (fun t => (A t).X) 0 := (dLoc Y r).continuousAt
  have hm : ContinuousAt (fun t => (A t).V) 0 := by
    change ContinuousAt (mass Y r a) 0
    have hd := (dDist Y r).continuousAt
    unfold mass
    fun_prop
  have hb : ContinuousAt (fun t => 1-(Y.e*(A t).X/Y.B)*(Y.e*(A t).X/Y.B)) 0 := by fun_prop
  have hx : ContinuousAt (fun t => 1-Y.e*Y.e*(A t).X) 0 := by fun_prop
  filter_upwards [continuousAt_const.eventually_lt hm h₀.V,
    continuousAt_const.eventually_lt hb h₀.real,continuousAt_const.eventually_lt hx h₀.front]
    with u h₁ h₂ h₃
  exact ⟨H.pos,H.p,H.B,H.Z,H.U,H.K,h₁,h₂,h₃⟩
end Reference

end PL01.Family.TwoQuery.Slate.Motion.High
