import Papers.SpruceBranch
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Alpha
namespace Runs
local instance : NeZero cfg.n := ⟨by decide +kernel⟩
variable (H : Runs path s)
include H
lemma germ_x : AnalyticAt ℝ (fun t => (atE path t).x) s := by
  exact Follows.inside_test (E:=obs 0) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=0) (by decide)) []
lemma germ_d : AnalyticAt ℝ (fun t => (atE path t).d) s := by
  exact Follows.inside_test (E:=obs 11) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=11) (by decide)) []
lemma germ_R2 : AnalyticAt ℝ (fun t => (atE path t).R2) s := by
  exact Follows.inside_entry H (2 : Fin cfg.n) [false,true,true]
lemma germ_r2 : AnalyticAt ℝ (fun t => (atE path t).r2) s := by
  exact Follows.inside_entry H (2 : Fin cfg.n) [false,true,true,false]
lemma germ_rate : AnalyticAt ℝ (fun t => (atE path t).rate) s := by
  exact Follows.inside_test (E:=obs 12) (k:=.pos) H
    (List.getElem_mem (l:=tests) (n:=12) (by decide)) []
lemma germ_sep : AnalyticAt ℝ (fun t => (atE path t).sep) s := by
  exact Follows.inside_test (E:=obs 18) (k:=.crosses) H
    (List.getElem_mem (l:=tests) (n:=18) (by decide)) []
lemma germ_top : AnalyticAt ℝ (fun t => ((atE path t).alpha*((atE path t).L*((atE path t).y/(atE path t).k)))) s := by
  exact Follows.inside_entry H (2 : Fin cfg.n) [false,false]
lemma germ_den : AnalyticAt ℝ (fun t => ((((atE path t).s*((atE path t).y/(atE path t).k))/(atE path t).z)+((((atE path t).x*(atE path t).o)/(atE path t).t)/(atE path t).C))) s := by
  exact Follows.inside_entry H (2 : Fin cfg.n) [true,false]
end Runs
end Alpha

end PL01.Family.TwoQuery.Slate
