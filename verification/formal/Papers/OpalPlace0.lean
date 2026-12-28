import Papers.OpalCompare
import Papers.OpalJoinHalf
import Papers.OpalMarks
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

namespace JoinHalf

lemma in_left : (1/2:ℝ)∈Icc halfPin.val halfPin.val := by norm_num [halfPin,Pin.val]
lemma in_right : (1:ℝ)∈Icc onePin.val onePin.val := by norm_num [onePin,Pin.val]

lemma right_cover : Alpha.Runs Alpha.path (1:ℝ) := by
  apply Alpha.regular
  norm_num [mem_Icc]

lemma near_left : central Alpha.cfg target (transfer Alpha.cfg convert (1/2:ℝ) (Upper.path (1/2:ℝ))) := by
  refine move_center (J:=Alpha.cfg) (V:=Upper.path) (G:=convert) (O:=adapters) Upper.checked064.toTested left_window in_left ?_ left_box (by decide +kernel)
  apply Upper.here064
  norm_num [mem_Icc]

lemma near_right : central Alpha.cfg target (Alpha.path (1:ℝ)) := by
  apply raw_center Alpha.checked158.toTested right_window in_right _ right_box
  apply Alpha.here158
  norm_num [mem_Icc]

lemma identify (h : Alpha.system.real Alpha.cfg.n (1:ℝ) (transfer Alpha.cfg convert (1/2:ℝ) (Upper.path (1/2:ℝ)))=0) :
    (transfer Alpha.cfg convert (1/2:ℝ) (Upper.path (1/2:ℝ)))=Alpha.path (1:ℝ) :=
  same_center good constant_box span.1 span.2 in_right near_left near_right h
    (Follows.satisfies right_cover)
end JoinHalf

end PL01.Family.TwoQuery.Slate
