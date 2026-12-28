import Papers.OpalIdentity
import Papers.CedarAPath
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}
namespace Alpha

lemma section36 : Strip system tests patch000 patch036 :=
  ((part000_019.append part020_029 (by unfold Patch.touches;decide +kernel) edge019).append
    part030_034 (by unfold Patch.touches;decide +kernel) edge029).append
    part035_036 (by unfold Patch.touches;decide +kernel) edge034

lemma sides000 : patch000.left= (6387:ℝ)/16384 ∧ patch000.right= (6419:ℝ)/16384 := by
  have hm : patch000.mid=12806*2^113 := by decide +kernel
  have hw : patch000.width=32*2^114 := by decide +kernel
  simp only [Patch.left,Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,units,hm,hw]
  norm_num
lemma here000 (hx : x∈Icc ((6387:ℝ)/16384) ((6419:ℝ)/16384)) :
    path x=patch000.branch system x := by
  apply part000_158.at_left
  · rw [first,last]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hx
  rwa [sides000.1,sides000.2]

lemma sides036 : patch036.left= (7955:ℝ)/16384 ∧ patch036.right= (8019:ℝ)/16384 := by
  have hm : patch036.mid=15974*2^113 := by decide +kernel
  have hw : patch036.width=64*2^114 := by decide +kernel
  simp only [Patch.left,Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,units,hm,hw]
  norm_num
lemma here036 (hx : x∈Icc ((7955:ℝ)/16384) ((8019:ℝ)/16384)) :
    path x=patch036.branch system x := by
  apply part000_158.at_part section36
  · rw [first,last]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hx
  · rw [first,sides036.1];norm_num
  rwa [sides036.1,sides036.2]

lemma sides158 : patch158.left= (16339:ℝ)/16384 ∧ patch158.right= (16384:ℝ)/16384 := by
  have hm : patch158.mid=32723*2^113 := by decide +kernel
  have hw : patch158.width=45*2^114 := by decide +kernel
  simp only [Patch.left,Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,units,hm,hw]
  norm_num
lemma here158 (hx : x∈Icc ((16339:ℝ)/16384) ((16384:ℝ)/16384)) :
    path x=patch158.branch system x := by
  apply part000_158.at_right
  · rw [first,last]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hx
  rwa [sides158.1,sides158.2]
end Alpha

end PL01.Family.TwoQuery.Slate
