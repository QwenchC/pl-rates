import Papers.CedarDEnd
import Papers.CedarDReal
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}
namespace Delta

def path := part000_057.path.choose
theorem regular {s : ℝ} (hs : s∈Set.Icc (-1/1024:ℝ) (115/1024)) : Runs path s := by
  rw [← first,← last] at hs
  exact part000_057.path.choose_spec.1 s hs
lemma first_match : path =ᶠ[𝓝 patch000.left] patch000.branch system :=
  part000_057.path.choose_spec.2.1
lemma last_match : path =ᶠ[𝓝 patch057.right] patch057.branch system :=
  part000_057.path.choose_spec.2.2
theorem solution {s : ℝ} (hs : s∈Set.Icc (-1/1024:ℝ) (115/1024)) :
    system.real cfg.n s (path s)=0 ∧ ∀ i,AnalyticAt ℝ (fun x => path x i) s :=
  ⟨Follows.satisfies (regular hs),Follows.an (regular hs)⟩
end Delta

end PL01.Family.TwoQuery.Slate
