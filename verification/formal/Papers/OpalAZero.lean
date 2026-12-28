import Papers.OpalARead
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
namespace Alpha

lemma s_oneWay : Rising reads (6387/16384) (16384/16384) := by
  apply rises (fun _ hx => reads_an hx)
  intro x hx
  exact (regular hx).s_crosses

lemma sep_oneWay : Rising readsep (6387/16384) (16384/16384) := by
  apply rises (fun _ hx => readsep_an hx)
  intro x hx
  exact (regular hx).sep_crosses

theorem locate : ∃ u∈Ioo stepL.val stepR.val,Switch readsep (6387/16384) (16384/16384) u := by
  refine sep_oneWay.locate ?_ ?_ ?_ ?_ ?_
  · norm_num [stepL,Pin.val,mem_Icc]
  · norm_num [stepR,Pin.val,mem_Icc]
  · norm_num [stepL,stepR,Pin.val]
  · exact stepL_sign
  exact stepR_sign
def mark := locate.choose
lemma window : mark∈Ioo stepL.val stepR.val := locate.choose_spec.1
lemma atMark : Switch readsep (6387/16384) (16384/16384) mark := locate.choose_spec.2
lemma vanishes : readsep mark=0 := by simpa using atMark.at_zero
end Alpha

end PL01.Family.TwoQuery.Slate
