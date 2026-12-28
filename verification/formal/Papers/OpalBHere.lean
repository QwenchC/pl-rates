import Papers.OpalIdentity
import Papers.CedarBPath
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}
namespace Beta

lemma sides000 : patch000.left= (3694:ℝ)/16384 ∧ patch000.right= (3726:ℝ)/16384 := by
  have hm : patch000.mid=7420*2^113 := by decide +kernel
  have hw : patch000.width=32*2^114 := by decide +kernel
  simp only [Patch.left,Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,units,hm,hw]
  norm_num
lemma here000 (hx : x∈Icc ((3694:ℝ)/16384) ((3726:ℝ)/16384)) :
    path x=patch000.branch system x := by
  apply part000_057.at_left
  · rw [first,last]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hx
  rwa [sides000.1,sides000.2]

lemma sides002 : patch002.left= (3758:ℝ)/16384 ∧ patch002.right= (3790:ℝ)/16384 := by
  have hm : patch002.mid=7548*2^113 := by decide +kernel
  have hw : patch002.width=32*2^114 := by decide +kernel
  simp only [Patch.left,Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,units,hm,hw]
  norm_num
lemma here002 (hx : x∈Icc ((3758:ℝ)/16384) ((3790:ℝ)/16384)) :
    path x=patch002.branch system x := by
  apply part000_057.at_part (part000_001.append checked002.strip (by unfold Patch.touches;decide +kernel) edge001)
  · rw [first,last]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hx
  · rw [first,sides002.1];norm_num
  rwa [sides002.1,sides002.2]

lemma sides057 : patch057.left= (6338:ℝ)/16384 ∧ patch057.right= (6390:ℝ)/16384 := by
  have hm : patch057.mid=12728*2^113 := by decide +kernel
  have hw : patch057.width=52*2^114 := by decide +kernel
  simp only [Patch.left,Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,units,hm,hw]
  norm_num
lemma here057 (hx : x∈Icc ((6338:ℝ)/16384) ((6390:ℝ)/16384)) :
    path x=patch057.branch system x := by
  apply part000_057.at_right
  · rw [first,last]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hx
  rwa [sides057.1,sides057.2]
end Beta

end PL01.Family.TwoQuery.Slate
