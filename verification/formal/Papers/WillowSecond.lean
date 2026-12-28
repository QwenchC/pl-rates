import Papers.WillowCauchy
open Finset Set Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {A : Grid} {D E : Patch A} {F : System} {P : List Rule}
variable {x y s t : ℝ} {e : Expr} {J : Jet} {z : ℂ}
variable {m : ℤ} {n k i : ℕ}

variable {f : ℂ → ℂ} {B : ℝ}

lemma complex_analytic_at (hf : ∀ z, ‖z‖<1 → DifferentiableAt ℂ f z) (hz : ‖z‖<1) :
    AnalyticAt ℂ f z := by
  have h : DifferentiableOn ℂ f (ball 0 1) :=
    fun u hu => (hf u (mem_ball_zero_iff.mp hu)).differentiableWithinAt
  exact h.analyticAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))

lemma curvature_bound (hf : ∀ z, ‖z‖<1 → DifferentiableAt ℂ f z)
    (u a b c : ℂ) (hb : ∀ z,‖z‖≤1 → ‖u*f z-(a+b*z+c*z^2)‖≤B)
    (hz : ‖z‖≤1/2) : ‖u*deriv (deriv f) z-2*c‖≤25*B := by
  let g := fun t => u*f t-(a+b*t+c*t^2)
  have h₁ (t : ℂ) (ht : ‖t‖<1) :
      HasDerivAt g (u*deriv f t-(b+2*c*t)) t := by
    have h := hasDerivAt_id' t
    convert! ((hf t ht).hasDerivAt.const_mul u).sub
      (((h.const_mul b).const_add a).add ((h.pow 2).const_mul c)) using 1
    ring
  have ht : ‖z‖<1 := by linarith
  have he : (fun t => u*deriv f t-(b+2*c*t)) =ᶠ[𝓝 z] deriv g := by
    filter_upwards [continuousAt_id.norm.eventually_lt continuousAt_const ht] with t et
    exact (h₁ t et).deriv.symm
  have hi : HasDerivAt (fun t => u*deriv f t-(b+2*c*t)) (u*deriv (deriv f) z-2*c) z := by
    have h := (complex_analytic_at hf ht).deriv.differentiableAt.hasDerivAt
    convert! (h.const_mul u).sub (((hasDerivAt_id' z).const_mul (2*c)).const_add b) using 1
    ring
  rw [← (hi.congr_of_eventuallyEq he.symm).deriv]
  exact complex_twice (fun _ h => (h₁ _ h).differentiableAt) hb hz

end PL01.Family.TwoQuery.Slate
