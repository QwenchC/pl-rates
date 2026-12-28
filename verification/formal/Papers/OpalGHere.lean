import Papers.OpalIdentity
import Papers.CedarGPath
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}
namespace Gamma

lemma sides000 : patch000.left= (1816:ℝ)/16384 ∧ patch000.right= (1824:ℝ)/16384 := by
  have hm : patch000.mid=3640*2^113 := by decide +kernel
  have hw : patch000.width=8*2^114 := by decide +kernel
  simp only [Patch.left,Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,units,hm,hw]
  norm_num
lemma here000 (hx : x∈Icc ((1816:ℝ)/16384) ((1824:ℝ)/16384)) :
    path x=patch000.branch system x := by
  apply part000_104.at_left
  · rw [first,last]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hx
  rwa [sides000.1,sides000.2]

lemma sides104 : patch104.left= (3668:ℝ)/16384 ∧ patch104.right= (3696:ℝ)/16384 := by
  have hm : patch104.mid=7364*2^113 := by decide +kernel
  have hw : patch104.width=28*2^114 := by decide +kernel
  simp only [Patch.left,Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,units,hm,hw]
  norm_num
lemma here104 (hx : x∈Icc ((3668:ℝ)/16384) ((3696:ℝ)/16384)) :
    path x=patch104.branch system x := by
  apply part000_104.at_right
  · rw [first,last]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hx
  rwa [sides104.1,sides104.2]
end Gamma

end PL01.Family.TwoQuery.Slate
