import Papers.JuniperStraight
import Papers.JuniperLocations
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' η D : ℝ}
namespace Delta.Data.Good
variable (H : Y.Good)
include H

lemma lateDepth (hu : u∈Icc Y.stop Y.S) :
    1+((1-u)/√(Y.S*(1-u)))^2≤Y.energy := by
  rw [H.lateSlope hu]
  exact le_trans (add_le_add_right
    (div_le_div_of_nonneg_right (sub_le_sub_left hu.1 _) H.S.le) _) H.pastStop.le
lemma late_hold (hu : u∈Icc Y.stop Y.S) :
    Y.Hold u (√(Y.S*(1-u))) (Y.S-u) :=
  H.straight (H.latePlace hu) (H.lateDepth hu) (sub_add_cancel _ _).ge

lemma dock (J : Y.Ready) :
    Docked (Y.e^2) Y.row.R Y.z Y.row.terminalRadius (1+(Y.S-Y.S)) := by
  have h₀ := right_mem_Icc.mpr H.bound_S
  have P := H.latePlace h₀
  have Q := P.free H
  have he : Y.S^2+(√(Y.S*(1-Y.S)))^2=Y.S := by rw [P.cost];ring
  have hs := H.final_base P (H.lateDepth h₀) J
  have hsc : scale (Y.e^2) Y.row.R Y.row.r=Y.S := H.frame.sc
  exact (Q.landing he).from_paths (sq_pos_of_pos H.pos) H.sorted (P.small H).2
    (congrArg (·-Y.S) hsc.symm) hs
end Delta.Data.Good

end PL01.Family.TwoQuery.Slate
