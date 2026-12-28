import Papers.FlintMoments
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}

namespace Tail
variable (D₀ : Tail K)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E} {T X : E → ℝ}
  (ht : ContDiffAt ℝ ω T x₀) (hx : ContDiffAt ℝ ω X x₀) (he : T x₀=0)
include ht hx he

lemma left_cda : ContDiffAt ℝ ω (fun t => D₀.left (T t) (X t)) x₀ := by
  have hh := D₀.head_cda
  have hb := D₀.alt_cda
  rw [←he] at hh hb
  exact (cc_cda (ht.mul (hh.comp x₀ ht)) hx).add
    ((ht.mul (hb.comp x₀ ht)).mul (cs_cda (ht.mul (hh.comp x₀ ht)) hx))

lemma right_cda : ContDiffAt ℝ ω (fun t => D₀.right (T t) (X t)) x₀ := by
  have hh := D₀.head_cda
  have hb := D₀.alt_cda
  have h₀ : D₀.head (T x₀)≠0 := by rw [he];exact D₀.axis0.fp.ne'
  rw [←he] at hh hb
  exact (cs_cda (ht.mul (hh.comp x₀ ht)) hx).add
    ((hb.comp x₀ ht).mul (ss_cda ht (hh.comp x₀ ht) hx h₀))

lemma one_cda :
    ContDiffAt ℝ ω (fun t => D₀.one (T t) (D₀.span (T t)*X t)) x₀ := by
  have h := D₀.analytic
  rw [←he] at h
  have hs := h.comp x₀ ht
  exact (D₀.left_cda ht hs he).sub (D₀.left_cda ht (hs.mul hx) he)

lemma two_cda :
    ContDiffAt ℝ ω (fun t => D₀.two (T t) (D₀.span (T t)*X t)) x₀ := by
  have h := D₀.analytic
  rw [←he] at h
  have hs := h.comp x₀ ht
  exact (D₀.right_cda ht hs he).sub (D₀.right_cda ht (hs.mul hx) he)

omit ht hx he in
lemma det_cont (x y : ℝ) :
    ContinuousAt (fun t : ℝ × ℝ × ℝ => D₀.det t.1 (D₀.span t.1*t.2.1) (D₀.span t.1*t.2.2)) (0,x,y) := by
  have a : ContDiffAt ℝ ω (fun t : ℝ × ℝ × ℝ => t.1) (0,x,y) := by fun_prop
  have b : ContDiffAt ℝ ω (fun t : ℝ × ℝ × ℝ => t.2.1) (0,x,y) := by fun_prop
  have c : ContDiffAt ℝ ω (fun t : ℝ × ℝ × ℝ => t.2.2) (0,x,y) := by fun_prop
  exact (((D₀.one_cda a b rfl).mul (D₀.two_cda a c rfl)).sub
    ((D₀.two_cda a b rfl).mul (D₀.one_cda a c rfl))).continuousAt
end Tail

end PL01.Family.Coin.Fixed.Core.Star.Fair
