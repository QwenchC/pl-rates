import Papers.OpalCompare
import Papers.OpalJoinOne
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

namespace JoinOne

lemma in_left : Beta.mark∈Icc firstL.val firstR.val := Ioo_subset_Icc_self Beta.window
lemma in_right : Beta.mark∈Icc firstL.val firstR.val := Ioo_subset_Icc_self Beta.window

lemma right_cover : Alpha.Runs Alpha.path Beta.mark := by
  apply Alpha.regular
  have h := in_right
  norm_num [firstL,firstR,Pin.val,mem_Icc] at *
  constructor <;> linarith

lemma near_left : central Alpha.cfg target (Beta.path Beta.mark) := by
  apply raw_center Beta.checked057.toTested left_window in_left _ left_box
  apply Beta.here057
  have h := in_left
  norm_num [firstL,firstR,Pin.val,mem_Icc] at *
  constructor <;> linarith

lemma near_right : central Alpha.cfg target (Alpha.path Beta.mark) := by
  apply raw_center Alpha.checked000.toTested right_window in_right _ right_box
  apply Alpha.here000
  have h := in_right
  norm_num [firstL,firstR,Pin.val,mem_Icc] at *
  constructor <;> linarith

lemma identify (h : Alpha.system.real Alpha.cfg.n Beta.mark (Beta.path Beta.mark)=0) :
    (Beta.path Beta.mark)=Alpha.path Beta.mark :=
  same_center good constant_box span.1 span.2 in_right near_left near_right h
    (Follows.satisfies right_cover)
end JoinOne

end PL01.Family.TwoQuery.Slate
