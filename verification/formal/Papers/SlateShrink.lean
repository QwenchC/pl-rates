import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic
open Filter Set Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → E} {u v : E}
variable {z t : ℂ} {R : ℝ}

structure Shrink (f : E → E) : Prop where
  limit : ∀ x,‖x‖≤1 → ‖f x‖≤1/8
  diff : ∀ {g : ℂ → E} {t : ℂ}, ‖g t‖≤1 → DifferentiableAt ℂ g t →
    DifferentiableAt ℂ (fun s => f (g s)) t

namespace Shrink
variable (H : Shrink f)
include H
lemma pair (hu : ‖u‖≤1) (hv : ‖v‖≤1) : dist (f u) (f v)≤1/4 := by
  rw [dist_eq_norm_sub]
  exact (norm_sub_le _ _).trans (by linarith [H.limit _ hu,H.limit _ hv])

lemma distance (hu : ‖u‖≤1/2) (hv : ‖v‖≤1/2) :
    dist (f u) (f v)≤1/2*dist u v := by
  by_cases h : u=v
  · simp [h]
  have hp := dist_pos.mpr h
  by_cases hb : dist u v<1/2
  · let r := (1/2)/dist u v
    let g := fun s : ℂ => v+s • (u-v)
    have he {s : ℂ} (hs : s∈ball 0 r) : ‖g s‖≤1 := by
      rw [mem_ball,dist_zero_right] at hs
      have hlt := (lt_div_iff₀ hp).mp hs
      refine (norm_add_le ..).trans ?_
      rw [norm_smul,← dist_eq_norm_sub]
      linarith
    have hd : DifferentiableOn ℂ (fun t => f (g t)) (ball 0 r) :=
      fun t ht => (H.diff (he ht) (by unfold g;fun_prop)).differentiableWithinAt
    have hg : MapsTo (fun t => f (g t)) (ball 0 r) (closedBall (f (g 0)) (1/4)) := by
      intro t ht
      apply H.pair (he ht)
      simp [g];linarith
    have h1 : (1:ℂ)∈ball 0 r := by
      rw [mem_ball,dist_zero_right,norm_one]
      exact (lt_div_iff₀ hp).mpr (by simpa using hb)
    have h₂ := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hg h1
    simp [g] at h₂
    exact h₂.trans_eq (by unfold r;rw [div_div_eq_mul_div];ring)
  exact (H.pair (by linarith : ‖u‖≤1) (by linarith : ‖v‖≤1)).trans (by linarith)

lemma unique (hu : ‖u‖≤1) (hv : ‖v‖≤1) (fu : f u=u) (fv : f v=v) : u=v := by
  have he := H.distance (show ‖u‖≤1/2 by linarith [H.limit u hu,congrArg norm fu])
    (show ‖v‖≤1/2 by linarith [H.limit v hv,congrArg norm fv])
  rw [fu,fv] at he
  exact dist_le_zero.mp (by linarith)
end Shrink

end PL01.Family.TwoQuery.Slate
