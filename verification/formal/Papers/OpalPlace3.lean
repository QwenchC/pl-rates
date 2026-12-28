import Papers.OpalCompare
import Papers.OpalJoinThree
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

namespace JoinThree

lemma in_left : Delta.mark∈Icc thirdL.val thirdR.val := Ioo_subset_Icc_self Delta.window
lemma in_right : Delta.mark∈Icc thirdL.val thirdR.val := Ioo_subset_Icc_self Delta.window

lemma right_cover : Gamma.Runs Gamma.path Delta.mark := by
  apply Gamma.regular
  have h := in_right
  norm_num [thirdL,thirdR,Pin.val,mem_Icc] at *
  constructor <;> linarith

lemma near_left : central Gamma.cfg target (transfer Gamma.cfg convert Delta.mark (Delta.path Delta.mark)) := by
  refine move_center (J:=Gamma.cfg) (V:=Delta.path) (G:=convert) (O:=adapters) Delta.checked057.toTested left_window in_left ?_ left_box (by decide +kernel)
  apply Delta.here057
  have h := in_left
  norm_num [thirdL,thirdR,Pin.val,mem_Icc] at *
  constructor <;> linarith

lemma near_right : central Gamma.cfg target (Gamma.path Delta.mark) := by
  apply raw_center Gamma.checked000.toTested right_window in_right _ right_box
  apply Gamma.here000
  have h := in_right
  norm_num [thirdL,thirdR,Pin.val,mem_Icc] at *
  constructor <;> linarith

lemma identify (h : Gamma.system.real Gamma.cfg.n Delta.mark (transfer Gamma.cfg convert Delta.mark (Delta.path Delta.mark))=0) :
    (transfer Gamma.cfg convert Delta.mark (Delta.path Delta.mark))=Gamma.path Delta.mark :=
  same_center good constant_box span.1 span.2 in_right near_left near_right h
    (Follows.satisfies right_cover)
end JoinThree

end PL01.Family.TwoQuery.Slate
