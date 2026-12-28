import Papers.MyrtleTests
import Papers.HazelA6R
import Papers.HazelA7R
import Papers.HazelA6S
import Papers.HazelA7S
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

lemma getA6R (H : lawA6R.okay (args Y.e Y.v)) : vary Y (direct false) := by
  obtain ⟨a,ha,hb,hc⟩ := simple H rfl
  exact ⟨a,ha rfl,hc⟩

lemma getA7R (H : lawA7R.okay (args Y.e Y.v)) : vary Y (direct true) := by
  obtain ⟨a,ha,hb,hc⟩ := simple H rfl
  exact ⟨a,ha rfl,hc⟩

lemma getA6S (H : lawA6S.okay (args Y.e Y.v)) : vary Y (shoulder false) := by
  obtain ⟨a,ha,hb,hc⟩ := simple H rfl
  exact ⟨a,ha rfl,hc⟩

lemma getA7S (H : lawA7S.okay (args Y.e Y.v)) : vary Y (shoulder true) := by
  obtain ⟨a,ha,hb,hc⟩ := simple H rfl
  exact ⟨a,ha rfl,hc⟩
end Way

end PL01.Family.TwoQuery.Slate.Motion
