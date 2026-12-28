import Papers.NettleSetup
import Papers.HazelG0L
import Papers.HazelB0L
import Papers.HazelA6L
import Papers.HazelA7L
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {t s u v x : ℝ} {b : Bool}
namespace Slide

open Plane
set_option maxHeartbeats 8000000
set_option maxRecDepth 32000
lemma getG (h : lawG0L.okay (args Y.e Y.v)) : proofG Y := by
  obtain ⟨_,_,_,h'⟩ := simple h rfl
  exact h'
lemma getB (h : lawB0L.okay (args Y.e Y.v)) : proofB Y := by
  obtain ⟨_,_,_,h'⟩ := simple h rfl
  exact h'
lemma get6 (h : lawA6L.okay (args Y.e Y.v)) : proofA Y false := by
  obtain ⟨_,_,_,h'⟩ := simple h rfl
  exact h'
lemma get7 (h : lawA7L.okay (args Y.e Y.v)) : proofA Y true := by
  obtain ⟨_,_,_,h'⟩ := simple h rfl
  exact h'
end Slide

end PL01.Family.TwoQuery.Slate.Motion
