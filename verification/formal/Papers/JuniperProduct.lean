import Papers.JuniperDifferential
import Papers.JuniperScalar
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' P T η D : ℝ}
namespace Delta.Data.Good
variable (H : Y.Good)
include H

lemma invW_diff : HasDerivAt (fun t => 1/Y.wid t^2) Y.invRate Y.x := by
  have he : (fun t => 1/Y.wid t^2)=(fun t => 1/Y.lin t+1/Y.C) := by
    ext u;rw [H.wid_sq,one_div_one_div]
  rw [he]
  exact H.inv_diff.add_const _
lemma top_diff : DifferentiableAt ℝ Y.top Y.x := by
  have h := H.lin_pos Y.x
  have hc := H.cos_pos Y.x
  unfold Data.top
  have hb := Y.lin_diff.differentiableAt
  have ho := H.cos_diff.differentiableAt
  fun_prop (disch:=positivity)
lemma endT_diff : DifferentiableAt ℝ Y.endT Y.x := by
  have h := Real.sqrt_pos.mp (H.endT_pos Y.x)
  exact (H.inv_diff.differentiableAt.const_sub Y.energy).sqrt h.ne'
lemma wid_diff : DifferentiableAt ℝ Y.wid Y.x := by
  have h := add_pos (one_div_pos.mpr (H.lin_pos Y.x)) (one_div_pos.mpr H.C)
  exact (differentiableAt_const (1:ℝ)).div ((H.inv_diff.differentiableAt.add_const (1/Y.C)).sqrt h.ne')
    (Real.sqrt_pos.mpr h).ne'
lemma fixed : HasDerivAt (fun t => Pattern.reach (Y.wid t) (Y.endT t)^2) 0 Y.x := by
  simp only [H.arrives]
  exact hasDerivAt_const _ _
lemma cost_differential :
    HasDerivAt Y.costG (-Y.cosRate*m₀ Y.w Y.tau Y.t+Y.tauRate*m₁ Y.w Y.tau Y.t+
      Y.o*m₂ Y.w Y.tau Y.t*Y.invRate/2) Y.x := by
  have h := Variation.product_rule (H.wid_pos Y.x) H.wid_diff.hasDerivAt
    H.top_diff.hasDerivAt H.endT_diff.hasDerivAt H.invW_diff H.fixed H.cos_diff H.tau_diff
  rw [Good.w_init,H.top_init,H.t_init,H.cos_init] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [continuousAt_id.eventually_lt Y.lin_diff.continuousAt
    (show id Y.x<Y.lin Y.x by rw [Y.lin_eq];exact H.xB)] with u hu
  exact H.cost hu
end Delta.Data.Good

end PL01.Family.TwoQuery.Slate
