import Papers.CedarTail
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
open Finset Filter Metric
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxRecDepth 8000
variable {A : Grid} {n : ℕ} {t z : ℂ} {s : ℝ}
namespace Patch
variable (D : Patch A) (F : System) (e : Expr)

def cfun (z : ℂ) := e.curve D.hints (args (D.localTime z) (D.analyticRoot F z))
def val (s : ℝ) := e.real (args (D.time s) (D.root F s))
def ctail (z : ℂ) := (A.unit:ℂ)*D.cfun F e z-
  ((A.atInt (D.obs e) 0:ℂ)+A.atInt (D.obs e) 1*z)
end Patch
namespace Patch.Tested
variable {D : Patch A} {F : System} {e : Expr} (H : D.Tested F) (h : (D.obs e).ok=true)
include H h

lemma hol (hz : ‖z‖<1) : DifferentiableAt ℂ (D.cfun F e) z :=
  (H.observe_complex e h hz).1
lemma real_obs (hs : |s|≤1) : D.cfun F e s=(D.val F e s:ℂ) := by
  rw [Patch.cfun,Patch.analyticRoot,H.stays hs]
  exact (H.observe e hs h).2.2 ⟨rfl,rfl⟩
lemma line (hz : ‖z‖≤1) : ‖D.ctail F e z‖≤A.rest (D.obs e) := by
  have hu := (H.small_correction hz).trans (by norm_num : (1:ℝ)/8≤1)
  let V := inst H.size hz hu 0 0
  exact Encloses.line H.size (e.link D.hints (V.input D) h).1 V.atPoint.dom
lemma tail_hol (hz : ‖z‖<1) : DifferentiableAt ℂ (D.ctail F e) z :=
  ((H.hol h hz).const_mul _).sub (differentiableAt_const _ |>.add
    (differentiableAt_id.const_mul _))
lemma derivative (hz : ‖z‖≤1/2) :
    ‖(A.unit:ℂ)*deriv (D.cfun F e) z-A.atInt (D.obs e) 1‖≤3*(A.rest (D.obs e):ℝ) := by
  have hi (y : ℂ) (hy : y∈closedBall z (1/3)) : ‖y‖<1 := by
    have h₁ := norm_sub_norm_le y z
    rw [mem_closedBall,dist_eq_norm_sub] at hy
    linarith
  have hd : DifferentiableOn ℂ (D.ctail F e) (closedBall z (1/3)) :=
    fun y hy => (H.tail_hol h (hi y hy)).differentiableWithinAt
  have hn := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/3)
    (hd.diffContOnCl_ball (fun _ hx => hx)) (fun y hy => H.line h (hi y (sphere_subset_closedBall hy)).le)
  have hv : HasDerivAt (D.ctail F e)
      ((A.unit:ℂ)*deriv (D.cfun F e) z-A.atInt (D.obs e) 1) z := by
    have ht := ((H.hol h (by linarith : ‖z‖<1)).hasDerivAt.const_mul (A.unit:ℂ)).sub
      (((hasDerivAt_id' z).const_mul (A.atInt (D.obs e) 1:ℂ)).const_add (A.atInt (D.obs e) 0:ℂ))
    simpa only [ctail,mul_one] using! ht
  rw [← hv.deriv]
  exact hn.trans_eq (by ring)
end Patch.Tested

end PL01.Family.TwoQuery.Slate
