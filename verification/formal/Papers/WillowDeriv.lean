import Papers.WillowTie
open Finset Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

variable {f : ℝ → ℝ}

lemma Patch.time_rate (D : Patch A) (t : ℝ) : HasDerivAt D.time D.span t := by
  simpa only [mul_one] using!
    (((hasDerivAt_id' t).const_mul D.span).const_add D.center)

namespace Patch.Tested
variable (H : D.Tested F) (ha : AnalyticAt ℝ f x)
    (he : f ∘ D.time =ᶠ[𝓝 (D.coord x)] D.val F e)
include H ha he

lemma first_rate : deriv (D.val F e) (D.coord x)=deriv f x*D.span := by
  have h₁ : HasDerivAt f (deriv f x) (D.time (D.coord x)) := by
    rw [H.time_coord];exact ha.differentiableAt.hasDerivAt
  exact ((h₁.comp _ (D.time_rate _)).congr_of_eventuallyEq he.symm).deriv

lemma second_rate : deriv (deriv (D.val F e)) (D.coord x)=
    deriv (deriv f) x*D.span*D.span := by
  have h₁ : HasDerivAt (deriv f) (deriv (deriv f) x) (D.time (D.coord x)) := by
    rw [H.time_coord];exact ha.deriv.differentiableAt.hasDerivAt
  have hd := (h₁.comp _ (D.time_rate _)).mul_const D.span
  apply HasDerivAt.deriv
  apply hd.congr_of_eventuallyEq
  have ht : Tendsto D.time (𝓝 (D.coord x)) (𝓝 x) := by
    simpa only [H.time_coord] using (D.time_rate (D.coord x)).continuousAt.tendsto
  filter_upwards [he.symm.deriv,ht.eventually ha.eventually_analyticAt] with u hu hv
  exact hu.trans (hv.differentiableAt.hasDerivAt.comp _ (D.time_rate _)).deriv
end Patch.Tested

end PL01.Family.TwoQuery.Slate
