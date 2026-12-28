import Papers.CedarObserve
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g : ℂ}
set_option maxRecDepth 4000

open Filter Metric Asymptotics Complex
open scoped Topology
variable {M : ℂ → ℂ} {B : ℝ}

lemma middle_bound (hm : ∀ t : ℂ,‖t‖≤1 → DifferentiableAt ℂ M t)
    (hb : ∀ t : ℂ,‖t‖≤1 → ‖M t‖≤B) : ‖deriv M 0‖≤B := by
  have hd : DifferentiableOn ℂ M (closedBall 0 1) :=
    fun t ht => (hm t (mem_closedBall_zero_iff.mp ht)).differentiableWithinAt
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
    (hd.diffContOnCl_ball (fun _ ht => ht)) (fun t ht => hb _ (mem_closedBall_zero_iff.mp
      (sphere_subset_closedBall ht)))
  rwa [div_one] at h

lemma second_order (hm : ∀ t : ℂ,‖t‖≤1 → DifferentiableAt ℂ M t)
    (hb : ∀ t : ℂ,‖t‖≤1 → ‖M t‖≤B) (hz : ‖z‖≤1) :
    ‖M z-M 0-z*deriv M 0‖≤3*B*‖z‖^2 := by
  let g := fun x : ℂ => M x-M 0-x*deriv M 0
  have hg : g 0=0 := by simp [g]
  have hd : DifferentiableOn ℂ g (ball 0 1) := by
    intro x hx
    have hu := hm _ (mem_ball_zero_iff.mp hx).le
    unfold g
    apply DifferentiableAt.differentiableWithinAt
    fun_prop
  have hd0 : HasDerivAt g 0 0 := by
    have hu := (hm 0 (by simp)).hasDerivAt
    simpa only [g,one_mul,sub_self] using!
      ((hu.sub_const (M 0)).sub ((hasDerivAt_id' (0:ℂ)).mul_const (deriv M 0)))
  have bound (x : ℂ) (hx : ‖x‖≤1) : ‖g x‖≤3*B := by
    apply (norm_sub_le ..).trans
    rw [norm_mul]
    have h₁ := mul_le_of_le_one_left (norm_nonneg (deriv M 0)) hx
    linarith [hb 0 (by simp),hb _ hx,middle_bound hm hb,norm_sub_le (M x) (M 0)]
  change ‖g z‖≤_
  rcases hz.eq_or_lt with h|h
  · rw [h,one_pow,mul_one];exact bound _ hz
  have hmap : Set.MapsTo g (ball 0 1) (closedBall (g 0) (3*B)) := by
    rw [hg]
    exact fun x hx => mem_closedBall_zero_iff.mpr (bound _ (mem_ball_zero_iff.mp hx).le)
  have hl : (fun w => g w-g 0) =o[𝓝 (0:ℂ)] (fun w => ‖w-(0:ℂ)‖^(1:ℕ)) := by
    simp only [pow_one]
    apply isLittleO_norm_right.mpr
    simpa using hd0.isLittleO
  have hs := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hmap hl
    (mem_ball_zero_iff.mpr h)
  simpa only [hg,dist_zero_right,div_one] using hs

end PL01.Family.TwoQuery.Slate.Plane
