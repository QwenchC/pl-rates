import Papers.CedarUAll
import Papers.CedarUReal
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}
namespace Upper
lemma units : cfg.unit=2^128 := by decide +kernel
lemma first : patch000.left= -1/256 := by
  have hm : patch000.mid=0*2^119 := by decide +kernel
  have hw : patch000.width=2*2^120 := by decide +kernel
  rw [Patch.left,Patch.time,Patch.center,Patch.span,Grid.real,Grid.real,units,hm,hw]
  norm_num
lemma last : patch064.right=129/256 := by
  have hm : patch064.mid=256*2^119 := by decide +kernel
  have hw : patch064.width=2*2^120 := by decide +kernel
  rw [Patch.right,Patch.time,Patch.center,Patch.span,Grid.real,Grid.real,units,hm,hw]
  norm_num

def path := part000_064.path.choose
theorem regular {s : ℝ} (hs : s∈Set.Icc (-1/256:ℝ) (129/256)) : Runs path s := by
  rw [← first,← last] at hs
  exact part000_064.path.choose_spec.1 s hs
lemma first_match : path =ᶠ[𝓝 patch000.left] patch000.branch system :=
  part000_064.path.choose_spec.2.1
lemma last_match : path =ᶠ[𝓝 patch064.right] patch064.branch system :=
  part000_064.path.choose_spec.2.2
theorem solution {s : ℝ} (hs : s∈Set.Icc (-1/256:ℝ) (129/256)) :
    system.real cfg.n s (path s)=0 ∧ ∀ i,AnalyticAt ℝ (fun x => path x i) s :=
  ⟨Follows.satisfies (regular hs),Follows.an (regular hs)⟩
end Upper

end PL01.Family.TwoQuery.Slate
