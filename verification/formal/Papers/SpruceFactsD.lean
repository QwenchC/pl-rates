import Papers.SpruceBranch
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Delta
namespace Runs
local instance : NeZero cfg.n := ⟨by decide +kernel⟩
variable (H : Runs path s)
include H
lemma germ_x : AnalyticAt ℝ (fun t => (atE path t).x) s := by
  exact Follows.inside_test (E:=obs 8) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=8) (by decide)) [true]
lemma germ_d : AnalyticAt ℝ (fun t => (atE path t).d) s := by
  exact Follows.inside_test (E:=obs 3) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=3) (by decide)) []
lemma germ_R2 : AnalyticAt ℝ (fun t => (atE path t).R2) s := by
  exact Follows.inside_test (E:=obs 11) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=11) (by decide)) [true]
lemma germ_r2 : AnalyticAt ℝ (fun t => (atE path t).r2) s := by
  exact Follows.inside_test (E:=obs 11) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=11) (by decide)) [true,false]
lemma germ_rate : AnalyticAt ℝ (fun t => (atE path t).rate) s := by
  exact Follows.inside_test (E:=obs 17) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=17) (by decide)) []
lemma germ_sep : AnalyticAt ℝ (fun t => (atE path t).sep) s := by
  exact Follows.inside_test (E:=obs 22) (k:=.down) H
    (List.getElem_mem (l:=tests) (n:=22) (by decide)) []
lemma germ_inv : AnalyticAt ℝ (fun t => (atE path t).inv) s := by
  exact Follows.inside_test (E:=obs 17) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=17) (by decide)) [true,true]
end Runs
end Delta

end PL01.Family.TwoQuery.Slate
