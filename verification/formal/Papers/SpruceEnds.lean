import Papers.SpruceSmooth
import Papers.SpruceFactsD
import Papers.SpruceFactsU
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Delta
lemma germs (h : Runs path s) (hn : (shape s).inv≠0) : SmoothData shape s := by
  have hn' : (atE path s).inv≠0 := hn
  exact ⟨(analyticAt_const.sub h.germ_x).div h.germ_inv hn',h.germ_d,h.germ_x,h.germ_R2,h.germ_r2⟩
lemma smooth (hs : s∈Ioc (0:ℝ) mark) : SmoothData shape s :=
  germs (regular (domain (Ioc_subset_Icc_self hs))) (solve hs).1.inv_gt.ne'
end Delta

namespace Upper
lemma germs (h : Runs path s) (hn : (atE path s).p≠0) : SmoothData shape s := by
  have he : AnalyticAt ℝ (fun u : ℝ => u) s := analyticAt_id
  refine ⟨?_,(he.mul h.germ_d).div h.germ_p hn,h.germ_x,h.germ_R2,(he.pow 2).mul h.germ_r2⟩
  simp only [shape,Data.score_eq]
  exact (he.pow 4).mul h.germ_score
lemma smooth (hs : s∈Ioc (0:ℝ) (1/2)) : SmoothData shape s :=
  germs (regular ⟨by linarith [hs.1],by linarith [hs.2]⟩) (good hs).p.ne'
end Upper

end PL01.Family.TwoQuery.Slate
