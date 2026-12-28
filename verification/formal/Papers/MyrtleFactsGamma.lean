import Papers.MyrtleTests
import Papers.HazelG1R
import Papers.HazelG2R
import Papers.HazelG3R
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {M : Way} {c a t s : ℝ} {b : Bool}
namespace Way
set_option maxHeartbeats 18000000
set_option maxRecDepth 64000
open Plane

lemma getG1R (H : lawG1R.okay (args Y.e Y.v)) : gamma Y (3/500) := by
  obtain ⟨a,ha,hb,hc⟩ := simple H rfl
  exact ⟨a,hb rfl,hc⟩

lemma getG2R (H : lawG2R.okay (args Y.e Y.v)) : gamma Y (3/100) := by
  obtain ⟨a,ha,hb,hc⟩ := simple H rfl
  exact ⟨a,hb rfl,hc⟩

lemma getG3R (H : lawG3R.okay (args Y.e Y.v)) : gamma Y (11/100) := by
  obtain ⟨a,ha,hb,hc⟩ := simple H rfl
  exact ⟨a,hb rfl,hc⟩
end Way

end PL01.Family.TwoQuery.Slate.Motion
