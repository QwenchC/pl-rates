import Papers.MapleVelocity
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {P : Node} {F : ℝ → Node}
namespace Along
variable (H : X.Root) (N : Along X F)
include H N

lemma dBase : HasDerivAt (fun t => 1/(F t).b^2) (swing F) 0 := by
  apply (N.dInv H).congr_of_eventuallyEq
  filter_upwards [N.near H] with u hu
  rw [hu.b2]
lemma dWidth : HasDerivAt (fun t => 1/((F t).w X.z)^2) (swing F) 0 := by
  apply ((N.dInv H).add_const (1/X.z^2)).congr_of_eventuallyEq
  filter_upwards [N.near H] with u hu using hu.w2
lemma dEnd : HasDerivAt (fun t => Pattern.reach (F t).b (F t).β^2) (2*endRate F) 0 := by
  apply (N.dr H).congr_of_eventuallyEq
  filter_upwards [N.near H] with u hu using hu.r2

lemma dJoint : HasDerivAt (fun t => Pattern.reach (F t).b ((F t).l X.z)^2)
    (2*innerRate F X.z) 0 := by
  rw [innerRate,mul_div_cancel₀ _ two_ne_zero]
  apply DifferentiableAt.hasDerivAt
  have hb := (N.db H).differentiableAt
  have hl := (N.dl H).differentiableAt
  unfold Pattern.reach
  fun_prop (disch:=positivity)
lemma dPair : HasDerivAt (fun t => Pattern.reach ((F t).w X.z) (F t).t^2)
    (2*innerRate F X.z) 0 := by
  apply (N.dJoint H).congr_of_eventuallyEq
  filter_upwards [N.near H] with u hu
  rw [reach_sq hu.w,reach_sq hu.b,hu.w2,hu.b2,Node.l,lengthT_sq];ring
lemma dCost : HasDerivAt (fun t => (F t).J₂ X.z) (endRate F) 0 := by
  have hd := ((N.dr H).div_const (2:ℝ)).sub_const X.q
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [N.before] with u hu
  change (F u).J₂ X.z=(F u).r2/2-X.q
  unfold Node.before at hu
  linarith
end Along

end PL01.Family.TwoQuery.Slate.Motion
