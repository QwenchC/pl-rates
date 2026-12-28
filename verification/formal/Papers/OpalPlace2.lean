import Papers.OpalCompare
import Papers.OpalJoinTwo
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

namespace JoinTwo

lemma in_left : Gamma.mark∈Icc secondL.val secondR.val := Ioo_subset_Icc_self Gamma.window
lemma in_right : Gamma.mark∈Icc secondL.val secondR.val := Ioo_subset_Icc_self Gamma.window

lemma right_cover : Beta.Runs Beta.path Gamma.mark := by
  apply Beta.regular
  have h := in_right
  norm_num [secondL,secondR,Pin.val,mem_Icc] at *
  constructor <;> linarith

lemma near_left : central Beta.cfg target (Gamma.path Gamma.mark) := by
  apply raw_center Gamma.checked104.toTested left_window in_left _ left_box
  apply Gamma.here104
  have h := in_left
  norm_num [secondL,secondR,Pin.val,mem_Icc] at *
  constructor <;> linarith

lemma near_right : central Beta.cfg target (Beta.path Gamma.mark) := by
  apply raw_center Beta.checked000.toTested right_window in_right _ right_box
  apply Beta.here000
  have h := in_right
  norm_num [secondL,secondR,Pin.val,mem_Icc] at *
  constructor <;> linarith

lemma identify (h : Beta.system.real Beta.cfg.n Gamma.mark (Gamma.path Gamma.mark)=0) :
    (Gamma.path Gamma.mark)=Beta.path Gamma.mark :=
  same_center good constant_box span.1 span.2 in_right near_left near_right h
    (Follows.satisfies right_cover)
end JoinTwo

end PL01.Family.TwoQuery.Slate
