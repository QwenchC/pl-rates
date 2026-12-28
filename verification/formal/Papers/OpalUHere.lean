import Papers.OpalIdentity
import Papers.CedarUPath
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}
namespace Upper

lemma sides000 : patch000.left= (-1:ℝ)/256 ∧ patch000.right= (1:ℝ)/256 := by
  have hm : patch000.mid=0*2^119 := by decide +kernel
  have hw : patch000.width=2*2^120 := by decide +kernel
  simp only [Patch.left,Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,units,hm,hw]
  norm_num
lemma here000 (hx : x∈Icc ((-1:ℝ)/256) ((1:ℝ)/256)) :
    path x=patch000.branch system x := by
  apply part000_064.at_left
  · rw [first,last]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hx
  rwa [sides000.1,sides000.2]

lemma sides064 : patch064.left= (127:ℝ)/256 ∧ patch064.right= (129:ℝ)/256 := by
  have hm : patch064.mid=256*2^119 := by decide +kernel
  have hw : patch064.width=2*2^120 := by decide +kernel
  simp only [Patch.left,Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,units,hm,hw]
  norm_num
lemma here064 (hx : x∈Icc ((127:ℝ)/256) ((129:ℝ)/256)) :
    path x=patch064.branch system x := by
  apply part000_064.at_right
  · rw [first,last]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hx
  rwa [sides064.1,sides064.2]
end Upper

end PL01.Family.TwoQuery.Slate
