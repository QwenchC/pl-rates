import Papers.SpruceSmooth
import Papers.SpruceFactsG
import Papers.SpruceFactsB
import Papers.SpruceFactsA
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Gamma
lemma germs (h : Runs path s) (hn : (shape s).inv≠0) : SmoothData shape s := by
  have hm := hn
  let Y := Runs.common path s
  change 0*Y.s/Y.z+Y.γ/Y.C≠0 at hm
  rw [zero_mul,zero_div,zero_add] at hm
  refine ⟨?_,h.germ_d,h.germ_x,h.germ_R2,h.germ_r2⟩
  simp only [score_eq]
  exact h.germ_top.div h.germ_den hm
lemma smooth (hs : s∈Icc Delta.mark mark) : SmoothData shape s :=
  germs (regular (domain hs)) (solve hs).1.inv_gt.ne'
end Gamma

namespace Beta
lemma germs (h : Runs path s) (hn : (shape s).inv≠0) : SmoothData shape s := by
  let Y : Alpha.Data := Runs.common path s
  have hm : Y.y/Y.k*Y.s/Y.z+Y.γ/Y.C≠0 := hn
  rw [mul_comm (Y.y/Y.k) Y.s] at hm
  refine ⟨?_,h.germ_d,h.germ_x,h.germ_R2,h.germ_r2⟩
  simp only [shape,Alpha.Data.score_eq]
  exact h.germ_top.div h.germ_den hm
lemma smooth (hs : s∈Icc Gamma.mark mark) : SmoothData shape s :=
  germs (regular (domain hs)) (solve hs).1.inv_gt.ne'
end Beta

namespace Alpha
lemma germs (h : Runs path s) (hn : (shape s).inv≠0) : SmoothData shape s := by
  let Y : Alpha.Data := atE path s
  have hm : Y.y/Y.k*Y.s/Y.z+Y.γ/Y.C≠0 := hn
  rw [mul_comm (Y.y/Y.k) Y.s] at hm
  refine ⟨?_,h.germ_d,h.germ_x,h.germ_R2,h.germ_r2⟩
  simp only [shape,Alpha.Data.score_eq]
  exact h.germ_top.div h.germ_den hm
lemma smooth (hs : s∈Icc Beta.mark 1) : SmoothData shape s :=
  germs (regular (domain hs)) (solve hs).1.inv_gt.ne'
end Alpha

end PL01.Family.TwoQuery.Slate
