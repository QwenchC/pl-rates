import Papers.YarrowTransport
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}
local instance : NeZero Delta.cfg.n := ⟨by decide +kernel⟩
open Delta
lemma region : Delta.mark∈Ioo (-1/1024:ℝ) (115/1024) := by
  have h := Delta.window
  norm_num [thirdL,thirdR,Pin.val,mem_Ioo] at h
  constructor <;> linarith [h.1,h.2]
lemma base : Delta.Runs Delta.path Delta.mark :=
  Delta.regular (Ioo_subset_Icc_self region)
lemma along : ∀ᶠ e in 𝓝 Delta.mark,(low e).Base := by
  filter_upwards [Ioo_mem_nhds region.1 region.2] with u hu
  exact (Delta.regular (Ioo_subset_Icc_self hu)).base
lemma solved : (low Delta.mark).Solved := JoinThree.endData
lemma side : (params Delta.mark).Good := by rw [same_at];exact JoinThree.image_good

namespace Germ
lemma germ_t : AnalyticAt ℝ (fun t => (low t).t) Delta.mark := by
  exact Follows.inside_test (E:=obs 5) (k:=.pos) base
    (List.getElem_mem (l:=tests) (n:=5) (by decide)) []
lemma germ_o : AnalyticAt ℝ (fun t => (low t).o) Delta.mark := by
  exact Follows.inside_entry base (0 : Fin cfg.n) [true,false]
lemma germ_y : AnalyticAt ℝ (fun t => (low t).y) Delta.mark := by
  exact Follows.inside_entry base (3 : Fin cfg.n) [true,false]
lemma germ_b : AnalyticAt ℝ (fun t => (low t).b) Delta.mark := by
  exact Follows.inside_entry base (0 : Fin cfg.n) [true,false,true]
lemma germ_z : AnalyticAt ℝ (fun t => (low t).z) Delta.mark := by
  exact Follows.inside_test (E:=obs 19) (k:=.up) base
    (List.getElem_mem (l:=tests) (n:=19) (by decide)) [true,true,false]
lemma germ_w : AnalyticAt ℝ (fun t => (low t).w) Delta.mark := by
  exact Follows.inside_test (E:=obs 17) (k:=.pos) base
    (List.getElem_mem (l:=tests) (n:=17) (by decide)) [false,false,false,false]
lemma germ_tau : AnalyticAt ℝ (fun t => (low t).tau) Delta.mark := by
  exact Follows.inside_test (E:=obs 5) (k:=.pos) base
    (List.getElem_mem (l:=tests) (n:=5) (by decide)) [false]
lemma germ_B : AnalyticAt ℝ (fun t => (low t).B) Delta.mark := by
  exact Follows.inside_test (E:=obs 1) (k:=.pos) base
    (List.getElem_mem (l:=tests) (n:=1) (by decide)) []
lemma germ_C : AnalyticAt ℝ (fun t => (low t).C) Delta.mark := by
  exact Follows.inside_test (E:=obs 2) (k:=.pos) base
    (List.getElem_mem (l:=tests) (n:=2) (by decide)) []
lemma germ_S : AnalyticAt ℝ (fun t => (low t).S) Delta.mark := by
  exact Follows.inside_test (E:=obs 6) (k:=.pos) base
    (List.getElem_mem (l:=tests) (n:=6) (by decide)) []
lemma germ_X : AnalyticAt ℝ (fun t => (low t).X) Delta.mark := by
  exact Follows.inside_test (E:=obs 0) (k:=.pos) base
    (List.getElem_mem (l:=tests) (n:=0) (by decide)) []
lemma germ_D : AnalyticAt ℝ (fun t => (low t).D) Delta.mark := by
  exact Follows.inside_test (E:=obs 4) (k:=.pos) base
    (List.getElem_mem (l:=tests) (n:=4) (by decide)) []

end Germ

end PL01.Family.TwoQuery.Slate.Boundary
