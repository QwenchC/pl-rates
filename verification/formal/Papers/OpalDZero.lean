import Papers.OpalDRead
import Papers.OpalZero
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}
namespace Delta

lemma j_oneWay : Rising (-readj) (-1/1024) (115/1024) := by
  apply falls (fun _ hx => readj_an hx)
  intro x hx
  exact Or.inr (Or.inr ((regular hx).j_down))

lemma mon_oneWay : Rising readmon (-1/1024) (115/1024) := by
  apply rises (fun _ hx => readmon_an hx)
  intro x hx
  exact Or.inr (Or.inr ((regular hx).mon_up))

lemma free_oneWay : Rising readfree (-1/1024) (115/1024) := by
  apply rises (fun _ hx => readfree_an hx)
  intro x hx
  exact Or.inr (Or.inr ((regular hx).free_up))

lemma sep_oneWay : Rising (-readsep) (-1/1024) (115/1024) := by
  apply falls (fun _ hx => readsep_an hx)
  intro x hx
  exact Or.inr (Or.inr ((regular hx).sep_down))

theorem locate : ∃ u∈Ioo thirdL.val thirdR.val,Switch (-readj) (-1/1024) (115/1024) u := by
  refine j_oneWay.locate ?_ ?_ ?_ ?_ ?_
  · norm_num [thirdL,Pin.val,mem_Icc]
  · norm_num [thirdR,Pin.val,mem_Icc]
  · norm_num [thirdL,thirdR,Pin.val]
  · exact neg_neg_of_pos thirdL_sign
  exact neg_pos.mpr thirdR_sign
def mark := locate.choose
lemma window : mark∈Ioo thirdL.val thirdR.val := locate.choose_spec.1
lemma atMark : Switch (-readj) (-1/1024) (115/1024) mark := locate.choose_spec.2
lemma vanishes : readj mark=0 := by simpa using atMark.at_zero
end Delta

end PL01.Family.TwoQuery.Slate
