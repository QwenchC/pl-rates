import Papers.SaffronMul
open Real Set Filter
noncomputable section
namespace PL01.Family.FineBounds
variable {x y : ℝ} {a b c d e f : ℤ}

namespace Box
lemma root (e f : ℤ) (p : Box x a b) (h : decide (0≤e ∧ 0≤f ∧ e*e ≤ a*D ∧ b*D ≤ f*f) = true) :
    Box (√x) e f := by
  obtain ⟨he,hf,hl,hu⟩ := of_decide_eq_true h
  have lo := (prod_hi hl).trans p.lo
  have hi := p.hi.trans (prod_lo hu)
  rw [←sq] at lo hi
  exact ⟨(Real.le_sqrt (div_nonneg (by exact_mod_cast he) plus.le)
    ((sq_nonneg _).trans lo)).mpr lo, (Real.sqrt_le_iff).mpr
        ⟨div_nonneg (by exact_mod_cast hf) plus.le,hi⟩⟩

lemma cubert (e f : ℤ) (p : Box x a b) {r : ℝ} (hr : 0 ≤ r) (hr' : r^3=x)
    (h : decide (0≤f ∧ e^3 ≤ a*D^2 ∧ b*D^2 ≤ f^3) = true) :
    Box r e f := by
  obtain ⟨hf,hl,hu⟩ := of_decide_eq_true h
  have hh (a c : ℤ) : q a ^ 3 ≤ q c ↔ a^3 ≤ c*D^2 := by
    unfold q
    rw [div_pow,show (D:ℝ)^3=(D:ℝ)^2*D by ring,
      show (a:ℝ)^3/((D:ℝ)^2*D)=(a:ℝ)^3/D^2/D by ring,div_le_div_iff_of_pos_right plus,
      div_le_iff₀ (sq_pos_of_pos plus)]
    norm_cast
  have hj : q b ≤ q f ^ 3 := by
    unfold q
    rw [div_pow,show (D:ℝ)^3=(D:ℝ)^2*D by ring,
      show (f:ℝ)^3/((D:ℝ)^2*D)=(f:ℝ)^3/D^2/D by ring,div_le_div_iff_of_pos_right plus,
      le_div_iff₀ (sq_pos_of_pos plus)]
    exact_mod_cast hu
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0) hr
    rw [hr'];exact ((hh _ _).mpr hl).trans p.lo
  · apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ)≠0)
      (show 0 ≤ q f from div_nonneg (by exact_mod_cast hf) plus.le)
    rw [hr'];exact p.hi.trans hj

lemma cap (e f : ℤ) (p : Box x a b)
    (h : decide ((e≤0 ∨ e≤a) ∧ b≤f ∧ 0≤f) = true) : Box (max x 0) e f := by
  obtain ⟨hl,hu,hf⟩ := of_decide_eq_true h
  constructor
  · rcases hl with h|h
    · exact (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) plus.le).trans (le_max_right _ _)
    · exact (ord h).trans (p.lo.trans (le_max_left _ _))
  · exact max_le (p.hi.trans (ord hu)) (div_nonneg (by exact_mod_cast hf) plus.le)

lemma square (e f : ℤ) (p : Box x a b)
    (h : decide (e*D ≤ a*a ∧ e*D ≤ a*b ∧ e*D ≤ b*a ∧ e*D ≤ b*b ∧
      a*a ≤ f*D ∧ a*b ≤ f*D ∧ b*a ≤ f*D ∧ b*b ≤ f*D) = true) : Box (x^2) e f := by
  rw [sq];exact mul _ _ p p h

end Box

end PL01.Family.FineBounds
