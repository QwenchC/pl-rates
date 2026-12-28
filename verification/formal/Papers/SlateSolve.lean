import Papers.SlateTube
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}

namespace Patch
variable (D : Patch A) (F : System)
def correction := solution (D.improve F)
def analyticRoot (z : ℂ) := D.point z (D.correction F z)
def cReal (s : ℝ) := showReal (D.correction F s)
def root (s : ℝ) := D.realPoint s (D.cReal F s)
end Patch
namespace Patch.Tested
variable {D : Patch A} {F : System} (H : D.Tested F)
include H

lemma form (z : ℂ) (u : State A) :
    D.improve F z u=u-((D.r:ℂ)⁻¹ • D.M) (D.residual F z u) := by
  have h : (D.r:ℂ)≠0 := by exact_mod_cast H.radius_pos.ne'
  funext i
  simp only [improve,scaled,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,LinearMap.smul_apply,
    mul_sub,inv_mul_cancel_left₀ h]
lemma residual_zero (hz : ‖z‖≤1) : D.residual F z (D.correction F z)=0 :=
  (H.tube.shrink hz).root (H.form z)
lemma unique (hz : ‖z‖≤1) {v : State A} (hv : ‖v‖≤1)
    (he : D.residual F z v=0) : v=D.correction F z :=
  (H.tube.shrink hz).only (H.form z) hv he
lemma small_correction (hz : ‖z‖≤1) : ‖D.correction F z‖≤1/8 :=
  H.tube.bound hz
lemma analytic (hz : ‖z‖<1) : AnalyticAt ℂ (D.analyticRoot F) z := by
  apply DifferentiableOn.analyticAt (s:=ball (0:ℂ) 1) _ (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
  intro t ht
  apply DifferentiableAt.differentiableWithinAt
  have hc : DifferentiableAt ℂ (D.correction F) t :=
    H.tube.holomorphic.differentiableAt (isOpen_ball.mem_nhds ht)
  apply differentiableAt_pi.mpr
  intro i
  exact (A.predict_diff (D.pred i.val) t).add ((differentiableAt_pi.mp hc i).const_mul (D.r:ℂ))
end Patch.Tested

end PL01.Family.TwoQuery.Slate
