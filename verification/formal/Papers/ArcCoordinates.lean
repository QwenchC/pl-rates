import Papers.ArcEdges
/-! Identification with the trigonometric form of Section 6. -/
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

open Anchor (theta Lens)

lemma time_angle (h : Lens a l d T) (ht : t ∈ Icc (0:ℝ) T) :
    theta a l d t ∈ Icc (0:ℝ) (π/2) ∧
    t=√(d/(a*(a-l)))*sin (theta a l d t) ∧
    spin a l d t ∈ Icc (0:ℝ) (π/2) := by
  have he := h.in_range ht
  have hn : 0 ≤ theta a l d t := arcsin_nonneg.mpr he.1
  have hm : theta a l d t ≤ π/2 := arcsin_le_pi_div_two _
  have hp := h.ha;have hk := h.kp;have hd := h.pos
  refine ⟨⟨hn,hm⟩,?_,mul_nonneg hk.le hn,(mul_le_of_le_one_left hn h.kl.le).trans hm⟩
  have hb : √(a*(a-l))=a*Anchor.gain a l := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (mul_pos hp hk).le).mp
    rw [sq_sqrt (mul_pos hp h.diff).le]
    linear_combination -a*h.ks
  rw [theta,sin_arcsin (by linarith [he.1] : -1 ≤ a*Anchor.gain a l*t/√d) he.2,sqrt_div hd.le,hb]
  field_simp

lemma curved_stroke (h : Lens a l d T) (ht : t ∈ Icc (0:ℝ) T) (x y : E) :
    stroke a l d x y t= (√d/l) •
      (cos (theta a l d t) • one (spin a l d t) x y+
      (sin (theta a l d t)/Anchor.gain a l) • two (spin a l d t) x y) := by
  have he := h.in_range ht
  have hn := sqrt_pos.mpr h.pos;have hp := h.hl;have hk := h.kp
  have hs : sin (theta a l d t)=a*Anchor.gain a l*t/√d :=
    sin_arcsin (by linarith [he.1]) he.2
  rw [stroke,ite_eq_right h.hl.ne',h.cos_eq ht,hs,velocity]
  match_scalars <;> field_simp

lemma linear_stroke (h : 0<a) (hd : 0<d) (ht : 0 ≤ t) (he : a*(a-0)*t^2 ≤ d) (x y : E) :
    a*t ∈ Icc (0:ℝ) (√d) ∧
    velocity a 0 d x y t=(a*t/√d) • x+√(1-a^2*t^2/d) • y := by
  have ha : a*t ≤ √d := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [mul_pow,sq_sqrt hd.le];nlinarith
  have hh := sqrt_pos.mpr hd
  refine ⟨⟨by positivity,ha⟩,?_⟩
  rw [flat_velocity h x y t d ⟨by positivity,(div_le_one hh).mpr ha⟩,
    div_pow,mul_pow,sq_sqrt hd.le]

end PL01.Family.Interp.Billiard
