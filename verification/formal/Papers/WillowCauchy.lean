import Papers.WillowTail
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
lemma within_ball {v : ℂ} (hv : v∈closedBall z (1/5)) :
    ‖v‖≤‖z‖+1/5 := by
  rw [mem_closedBall,dist_eq_norm_sub] at hv
  linarith [norm_sub_norm_le v z]
lemma complex_slope
    (hf : ∀ z,‖z‖<1 → DifferentiableAt ℂ f z) (hb : ∀ z,‖z‖≤1 → ‖f z‖≤B)
    (hz : ‖z‖≤3/4) : ‖deriv f z‖≤5*B := by
  have hi (v : ℂ) (hv : v∈closedBall z (1/5)) : ‖v‖<1 := by
    linarith [within_ball hv]
  have hd : DifferentiableOn ℂ f (closedBall z (1/5)) :=
    fun v hv => (hf v (hi v hv)).differentiableWithinAt
  have hn := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/5)
    (hd.diffContOnCl_ball (fun _ hx => hx)) (fun v hv => hb v (hi v (sphere_subset_closedBall hv)).le)
  exact hn.trans_eq (by ring)

lemma complex_twice
    (hf : ∀ z,‖z‖<1 → DifferentiableAt ℂ f z) (hb : ∀ z,‖z‖≤1 → ‖f z‖≤B)
    (hz : ‖z‖≤1/2) : ‖deriv (deriv f) z‖≤25*B := by
  have hi (v : ℂ) (hv : v∈closedBall z (1/5)) : ‖v‖≤3/4 := by
    linarith [within_ball hv]
  have hg : DifferentiableOn ℂ f (ball 0 1) :=
    fun x hx => (hf x (mem_ball_zero_iff.mp hx)).differentiableWithinAt
  have hd : DifferentiableOn ℂ (deriv f) (closedBall z (1/5)) := by
    intro v hv
    have h₁ : v∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by linarith [hi v hv])
    exact (hg.analyticAt (isOpen_ball.mem_nhds h₁)).deriv.differentiableAt.differentiableWithinAt
  have hn := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/5)
    (hd.diffContOnCl_ball (fun _ hx => hx))
    (fun v hv => complex_slope hf hb (hi v (sphere_subset_closedBall hv)))
  exact hn.trans_eq (by ring)

end PL01.Family.TwoQuery.Slate
