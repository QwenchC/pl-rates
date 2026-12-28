import Papers.OpalGRead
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
namespace Gamma

lemma post_oneWay : Rising readpost (1816/16384) (3696/16384) := by
  apply rises (fun _ hx => readpost_an hx)
  intro x hx
  exact (regular hx).post_crosses

lemma narrow_oneWay : Rising (-readnarrow) (1816/16384) (3696/16384) := by
  apply falls (fun _ hx => readnarrow_an hx)
  intro x hx
  exact (regular hx).narrow_falls

theorem locate : ∃ u∈Ioo secondL.val secondR.val,Switch (-readnarrow) (1816/16384) (3696/16384) u := by
  refine narrow_oneWay.locate ?_ ?_ ?_ ?_ ?_
  · norm_num [secondL,Pin.val,mem_Icc]
  · norm_num [secondR,Pin.val,mem_Icc]
  · norm_num [secondL,secondR,Pin.val]
  · exact neg_neg_of_pos secondL_sign
  exact neg_pos.mpr secondR_sign
def mark := locate.choose
lemma window : mark∈Ioo secondL.val secondR.val := locate.choose_spec.1
lemma atMark : Switch (-readnarrow) (1816/16384) (3696/16384) mark := locate.choose_spec.2
lemma vanishes : readnarrow mark=0 := by simpa using atMark.at_zero
end Gamma

end PL01.Family.TwoQuery.Slate
