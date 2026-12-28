import Papers.AcornRoot
import Papers.OasisTerms
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

open Upper

def scaledCarry (Y : Upper.Data) : ℝ :=
  (Y.V*((Y.e*Y.e)*Y.g)/Y.Z*(Y.P10-(Y.e*Y.X)*Y.P11/Y.y)+
    Y.X*Y.P12/Y.Z)/(Y.p*Y.iv)

theorem score_series : Along (fun t => (atE path t).score) returnQ.value := by
  have h := proved (W:=fun t => args t (path t)) actual_args match_returnQ
  unfold Expr.real at h
  rw [← numeric_eq] at h
  exact h

theorem sep_series : Along (fun t => (atE path t).sep) steps.value := by
  have h := proved (W:=fun t => args t (path t)) actual_args match_steps
  unfold Expr.real at h
  rw [← numeric_eq] at h
  exact h

theorem hold_series : Along (fun t => scaledCarry (atE path t)) carry.value := by
  have h := proved (W:=fun t => args t (path t)) actual_args match_carry
  unfold Expr.real at h
  rw [← numeric_eq] at h
  exact h

end PL01.Family.TwoQuery.Slate.Expansion
