import Papers.Slide
/-! Scalar angle, shared by the affine and curved velocity parametrizations. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
open Anchor (bar)
variable {d : ℝ}

def spin (a l d t : ℝ) := Anchor.gain a l * Anchor.theta a l d t

structure Interior (a l d t : ℝ) : Prop where
  hl : 0 ≤ l
  ha : l < a
  ht : 0 < t
  hd : a*(a-l)*t^2 < d

namespace Interior
variable (h : Interior a l d t)
include h

lemma ap : 0 < a := h.hl.trans_lt h.ha
lemma diff : 0 < a-l := sub_pos.mpr h.ha
lemma pos : 0 < d := (mul_pos (mul_pos h.ap h.diff) (pow_pos h.ht 2)).trans h.hd
lemma bp : 0 < bar a l d t := sqrt_pos.mpr (sub_pos.mpr h.hd)
lemma bs : bar a l d t^2=d-a*(a-l)*t^2 := sq_sqrt (sub_nonneg.mpr h.hd.le)

lemma dbar : HasDerivAt (bar a l d) (-(a*(a-l)*t)/bar a l d t) t := by
  have hp := sub_pos.mpr h.hd
  have hn := (sqrt_pos.mpr hp).ne'
  convert! ((((hasDerivAt_id' t).pow 2).const_mul (a*(a-l))).const_sub d).sqrt hp.ne' using 1
  simp only [Pi.pow_apply,bar];field_simp;ring

lemma ksq : (Anchor.gain a l)^2*a=a-l := by
  unfold Anchor.gain;rw [sq_sqrt (div_pos h.diff h.ap).le,div_mul_cancel₀ _ h.ap.ne']

lemma ratio : a*Anchor.gain a l*t/√d ∈ Ioo (0:ℝ) 1 ∧
    √(1-(a*Anchor.gain a l*t/√d)^2)=bar a l d t/√d := by
  have hd := h.pos;have ha := h.ap;have ht := h.ht
  have hk : 0 < Anchor.gain a l := sqrt_pos.mpr (div_pos h.diff h.ap)
  have he : (a*Anchor.gain a l*t/√d)^2=a*(a-l)*t^2/d := by
    rw [div_pow,mul_pow,mul_pow,sq_sqrt hd.le]
    congr 1;linear_combination a*t^2*h.ksq
  have hi := (div_lt_one hd).mpr h.hd
  rw [← he] at hi
  refine ⟨⟨by positivity,by nlinarith⟩,?_⟩
  rw [he,bar,← sqrt_div (sub_nonneg.mpr h.hd.le)]
  congr 1;field_simp

lemma dspin : HasDerivAt (spin a l d) ((a-l)/bar a l d t) t := by
  obtain ⟨⟨h1,h2⟩,h3⟩ := h.ratio
  have h4 := (hasDerivAt_arcsin (by linarith : a*Anchor.gain a l*t/√d ≠ -1) h2.ne).comp t
    (((hasDerivAt_id' t).const_mul (a*Anchor.gain a l)).div_const (√d))
  have hn := h.bp
  have hy := sqrt_pos.mpr h.pos
  convert! h4.const_mul (Anchor.gain a l) using 1
  rw [h3];field_simp
  linear_combination -h.ksq

lemma smooth_bar : ContDiffAt ℝ 1 (bar a l d) t := by
  exact (show ContDiffAt ℝ 1 (fun r => d-a*(a-l)*r^2) t by fun_prop).sqrt
    (sub_pos.mpr h.hd).ne'
lemma smooth_spin : ContDiffAt ℝ 1 (spin a l d) t := by
  have h0 := h.ratio.1
  apply contDiffAt_const.mul
  exact (contDiffAt_arcsin (by linarith [h0.1] : a*Anchor.gain a l*t/√d ≠ -1) h0.2.ne).comp t
    (show ContDiffAt ℝ 1 (fun r => a*Anchor.gain a l*r/√d) t by fun_prop)
end Interior

end PL01.Family.Interp.Billiard
