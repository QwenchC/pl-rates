import Papers.AcornSeries
import Papers.AcornProduct
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

namespace Pack
def series (P : Pack) (q : ℕ) : ℕ → Pack
  | 0 => nil
  | n+1 => (ratio 1 (2*q+1)).minus (P.times (P.series (q+1) n))
def arc (P : Pack) :=
  P.minus (((P.times P).times P).times ((P.times P).series 1 7))

lemma series_ok (P : Pack) (q n : ℕ) :
    (P.series q n).value=P.value.partialSum q n := by
  induction n generalizing q with
  | zero => exact nil_ok
  | succ n ih =>
    rw [series,sub_ok,ratio_ok _ _ (by omega),Nat.cast_one,mul_ok,ih,Seven.partialSum]
lemma arc_ok (P : Pack) : P.arc.value=Along.arcPoly P.value := by
  rw [arc,sub_ok,mul_ok,mul_ok,mul_ok,series_ok,mul_ok,Along.arcPoly]
end Pack

end PL01.Family.TwoQuery.Slate.Expansion
