import Papers.OpalIdentity
import Papers.CedarDPath
open Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t a b c u v : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}
namespace Delta

lemma sides000 : patch000.left= (-1:ℝ)/1024 ∧ patch000.right= (1:ℝ)/1024 := by
  have hm : patch000.mid=0*2^117 := by decide +kernel
  have hw : patch000.width=2*2^118 := by decide +kernel
  simp only [Patch.left,Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,units,hm,hw]
  norm_num
lemma here000 (hx : x∈Icc ((-1:ℝ)/1024) ((1:ℝ)/1024)) :
    path x=patch000.branch system x := by
  apply part000_057.at_left
  · rw [first,last]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hx
  rwa [sides000.1,sides000.2]

lemma sides057 : patch057.left= (113:ℝ)/1024 ∧ patch057.right= (115:ℝ)/1024 := by
  have hm : patch057.mid=228*2^117 := by decide +kernel
  have hw : patch057.width=2*2^118 := by decide +kernel
  simp only [Patch.left,Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,units,hm,hw]
  norm_num
lemma here057 (hx : x∈Icc ((113:ℝ)/1024) ((115:ℝ)/1024)) :
    path x=patch057.branch system x := by
  apply part000_057.at_right
  · rw [first,last]
    exact Icc_subset_Icc (by norm_num) (by norm_num) hx
  rwa [sides057.1,sides057.2]
end Delta

end PL01.Family.TwoQuery.Slate
