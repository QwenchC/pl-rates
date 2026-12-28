import Papers.SpruceBranch
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Upper
namespace Runs
local instance : NeZero cfg.n := ⟨by decide +kernel⟩
variable (H : Runs path s)
include H
lemma germ_x : AnalyticAt ℝ (fun t => (atE path t).x) s := by
  exact Follows.inside_entry H (2 : Fin cfg.n) [false,false,true,false,true]
lemma germ_d : AnalyticAt ℝ (fun t => (atE path t).d) s := by
  exact Follows.inside_test (E:=obs 12) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=12) (by decide)) []
lemma germ_R2 : AnalyticAt ℝ (fun t => (atE path t).R2) s := by
  exact Follows.inside_test (E:=obs 9) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=9) (by decide)) [false]
lemma germ_r2 : AnalyticAt ℝ (fun t => (atE path t).r2) s := by
  exact Follows.inside_test (E:=obs 9) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=9) (by decide)) [true,true]
lemma germ_rate : AnalyticAt ℝ (fun t => (atE path t).rate) s := by
  exact Follows.inside_test (E:=obs 15) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=15) (by decide)) [false]
lemma germ_sep : AnalyticAt ℝ (fun t => (atE path t).sep) s := by
  exact Follows.inside_test (E:=obs 18) (k:=.posOrUp) H
    (List.getElem_mem (l:=tests) (n:=18) (by decide)) []
lemma germ_score : AnalyticAt ℝ (fun t => (atE path t).score) s := by
  exact Follows.inside_test (E:=obs 16) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=16) (by decide)) [false]
lemma germ_T : AnalyticAt ℝ (fun t => (atE path t).T) s := by
  exact Follows.inside_test (E:=obs 6) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=6) (by decide)) []
lemma germ_p : AnalyticAt ℝ (fun t => (atE path t).p) s := by
  exact Follows.inside_test (E:=obs 7) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=7) (by decide)) []
end Runs
end Upper

end PL01.Family.TwoQuery.Slate
