import Papers.OpalBRead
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
namespace Beta

lemma wide_oneWay : Rising readwide (3694/16384) (6390/16384) := by
  apply rises (fun _ hx => readwide_an hx)
  intro x hx
  exact (regular hx).wide_crosses

lemma H_oneWay : Rising (-readH) (3694/16384) (6390/16384) := by
  apply falls (fun _ hx => readH_an hx)
  intro x hx
  exact (regular hx).H_falls

theorem locate : ∃ u∈Ioo firstL.val firstR.val,Switch (-readH) (3694/16384) (6390/16384) u := by
  refine H_oneWay.locate ?_ ?_ ?_ ?_ ?_
  · norm_num [firstL,Pin.val,mem_Icc]
  · norm_num [firstR,Pin.val,mem_Icc]
  · norm_num [firstL,firstR,Pin.val]
  · exact neg_neg_of_pos firstL_sign
  exact neg_pos.mpr firstR_sign
def mark := locate.choose
lemma window : mark∈Ioo firstL.val firstR.val := locate.choose_spec.1
lemma atMark : Switch (-readH) (3694/16384) (6390/16384) mark := locate.choose_spec.2
lemma vanishes : readH mark=0 := by simpa using atMark.at_zero
end Beta

end PL01.Family.TwoQuery.Slate
