import Papers.AcornAbsolute
import Papers.AcornMethod
import Papers.YarrowJunction
import Papers.WillowJump
import Papers.ZephyrMaximum
import Papers.TansyOrder
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Expansion
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

/-- Paper III, Theorem on the value profile. All decimal bounds are
    strict rational enclosures. The functions are those of the actual policy. -/
structure ProfileStatement : Prop where
  falling : StrictAntiOn objective (Ioo (0:ℝ) 1)
  convex : StrictConvexOn ℝ (Ioo (0:ℝ) 1) objective
  regular : ContDiffOn ℝ 1 objective (Ioo (0:ℝ) 1)
  piecewise : AnalyticOnNhd ℝ objective (Ioo (0:ℝ) 1 \ {p₃,p₂,p₁})
  order : 0<p₃ ∧ p₃<p₂ ∧ p₂<p₁ ∧ p₁<pStep ∧ pStep<1/2
  pos3 : p₃∈Ioo (1214845168393/10^14) (1214845168394/10^14)
  pos2 : p₂∈Ioo (4840499616941/10^14) (4840499616942/10^14)
  pos1 : p₁∈Ioo (13196539675140/10^14) (13196539675141/10^14)
  smooth3 : ContDiffAt ℝ 2 objective p₃
  jump3 : ¬DifferentiableAt ℝ (deriv (deriv objective)) p₃
  jump2 : ¬DifferentiableAt ℝ (deriv objective) p₂
  jump1 : ¬DifferentiableAt ℝ (deriv objective) p₁
  crossing : pStep∈Ioo (19270929762650/10^14) (19270929762651/10^14)
  shorter : ∀ p∈Ioo (0:ℝ) pStep, firstStep p< nextStep p
  equal : ∀ p∈Ioo (0:ℝ) 1, firstStep p=nextStep p ↔ p=pStep
  longer : ∀ p∈Ioo pStep 1, nextStep p<firstStep p
  reference : ∀ p∈Ioo (0:ℝ) 1, 0<Profile.root p ∧
    ∀ z : ℝ, arctan z+p/(1-p)*z=π/4 ↔ z=Profile.root p
  peak : ∃ p∈Ioo (501259749254404/10^16:ℝ) (501259749254405/10^16),
      Profile.gain objective p∈Ioo (407926582554972/10^16) (407926582554973/10^16) ∧
      p∈Ioo (0:ℝ) 1 ∧ ∀ q∈Ioo (0:ℝ) 1,q≠p → Profile.gain objective q<Profile.gain objective p
  limit : (fun t => Profile.gain objective (1-t)-π^2/64*t^4)
      =O[Profile.right] (fun t : ℝ => t^6)

theorem profile : ProfileStatement := by
  obtain ⟨hf,hc,hd,ha⟩ := shape_of_value
  refine ⟨hf,hc,hd,ha,pOrder,thirdDigits,secondDigits,firstDigits,Boundary.at_third,
    Boundary.no_third,second_jump,first_jump,stepDigits,fun _ h => first_shorter h,
    fun _ h => step_unique h,fun _ h => first_longer h,?_,Profit.unique_peak,leading⟩
  intro p hp
  have he := Profile.root_eq (Ioo_subset_Ico_self hp)
  exact ⟨Profile.pos (Ioo_subset_Ico_self hp),fun z =>
    ⟨fun hz => (convex_optimum_exists hp.1 hp.2).unique hz he,fun h => h.symm ▸ he⟩⟩

end PL01.Family.TwoQuery.Slate.Expansion
