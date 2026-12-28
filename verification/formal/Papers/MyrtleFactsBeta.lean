import Papers.MyrtleTests
import Papers.HazelB3R
import Papers.HazelB4R
import Papers.HazelB5R
import Papers.HazelB6R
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

lemma getB3R (H : lawB3R.okay (args Y.e Y.v)) : beta Y (early (11/100)) := by
  obtain ⟨a,ha,hb,hc⟩ := simple H rfl
  exact ⟨a,hb rfl,hc⟩

lemma getB4R (H : lawB4R.okay (args Y.e Y.v)) : beta Y plain := by
  obtain ⟨a,ha,hb,hc⟩ := simple H rfl
  exact ⟨a,hb rfl,hc⟩

lemma getB5R (H : lawB5R.okay (args Y.e Y.v)) : beta Y plain := by
  obtain ⟨a,ha,hb,hc⟩ := simple H rfl
  exact ⟨a,hb rfl,hc⟩

lemma getB6R (H : lawB6R.okay (args Y.e Y.v)) : vary Y plain := by
  obtain ⟨a,ha,hb,hc⟩ := simple H rfl
  exact ⟨a,ha rfl,hc⟩
end Way

end PL01.Family.TwoQuery.Slate.Motion
