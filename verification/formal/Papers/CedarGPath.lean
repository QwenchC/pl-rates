import Papers.CedarGAll
import Papers.CedarGReal
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}
namespace Gamma
lemma units : cfg.unit=2^128 := by decide +kernel
lemma first : patch000.left=1816/16384 := by
  have hm : patch000.mid=3640*2^113 := by decide +kernel
  have hw : patch000.width=8*2^114 := by decide +kernel
  rw [Patch.left,Patch.time,Patch.center,Patch.span,Grid.real,Grid.real,units,hm,hw]
  norm_num
lemma last : patch104.right=3696/16384 := by
  have hm : patch104.mid=7364*2^113 := by decide +kernel
  have hw : patch104.width=28*2^114 := by decide +kernel
  rw [Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,Grid.real,units,hm,hw]
  norm_num

def path := part000_104.path.choose
theorem regular {s : ℝ} (hs : s∈Set.Icc (1816/16384:ℝ) (3696/16384)) : Runs path s := by
  rw [← first,← last] at hs
  exact part000_104.path.choose_spec.1 s hs
lemma first_match : path =ᶠ[𝓝 patch000.left] patch000.branch system :=
  part000_104.path.choose_spec.2.1
lemma last_match : path =ᶠ[𝓝 patch104.right] patch104.branch system :=
  part000_104.path.choose_spec.2.2
theorem solution {s : ℝ} (hs : s∈Set.Icc (1816/16384:ℝ) (3696/16384)) :
    system.real cfg.n s (path s)=0 ∧ ∀ i,AnalyticAt ℝ (fun x => path x i) s :=
  ⟨Follows.satisfies (regular hs),Follows.an (regular hs)⟩
end Gamma

end PL01.Family.TwoQuery.Slate
