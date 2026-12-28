import Papers.FlaxBound
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {s : ℝ} {V : ℝ → Point Delta.cfg} {Y : Delta.Data}

namespace Delta.Runs
variable {v : ℝ → Point cfg} {x : ℝ} (H : Runs v x)
include H
lemma small_A : |x*(atE v x).z0|<1 := by
  apply small_of_square
  exact Follows.phi_eq H ⟨0,by decide⟩ [true,true,false,false,false]
lemma small_U : |x*(atE v x).zU|<1 := by
  apply small_of_square
  exact Follows.phi_obs H (E:=obs 23) (k:=.posOrUp)
    (List.getElem_mem (l:=tests) (n:=23) (by decide)) [true,true,true,false,true]
lemma small_K : |x*(atE v x).zK|<1 := by
  rw [Data.zK,Data.Wsq,sq]
  apply small_of_square
  exact Follows.phi_obs H (E:=obs 19) (k:=.up)
    (List.getElem_mem (l:=tests) (n:=19) (by decide)) [true,true,true,false,true]
end Delta.Runs

end PL01.Family.TwoQuery.Slate
