import Papers.SaffronFixed
/-! Four-corner rule and positive denominator rule. -/
open Real Set Filter
noncomputable section
namespace PL01.Family.FineBounds
variable {x y : ℝ} {a b c d e f : ℤ}

lemma corners {z : ℝ} (p : Box x a b) (r : Box y c d)
    (h₀ : z ≤ q a*q c) (h₁ : z ≤ q a*q d)
    (h₂ : z ≤ q b*q c) (h₃ : z ≤ q b*q d) : z ≤ x*y := by
  have choose (w : ℝ) (u : z ≤ w*q c) (v : z ≤ w*q d) : z ≤ w*y := by
    rcases le_total 0 w with h|h
    · exact u.trans (mul_le_mul_of_nonneg_left r.lo h)
    · exact v.trans (mul_le_mul_of_nonpos_left r.hi h)
  rcases le_total 0 y with h|h
  · exact (choose _ h₀ h₁).trans (mul_le_mul_of_nonneg_right p.lo h)
  · exact (choose _ h₂ h₃).trans (mul_le_mul_of_nonpos_right p.hi h)

namespace Box
lemma mul (e f : ℤ) (p : Box x a b) (r : Box y c d)
    (h : decide (e*D ≤ a*c ∧ e*D ≤ a*d ∧ e*D ≤ b*c ∧ e*D ≤ b*d ∧
      a*c ≤ f*D ∧ a*d ≤ f*D ∧ b*c ≤ f*D ∧ b*d ≤ f*D) = true) : Box (x*y) e f := by
  obtain ⟨l,i,j,k,u,v,w,t⟩ := of_decide_eq_true h
  refine ⟨corners p r (prod_lo l) (prod_lo i) (prod_lo j) (prod_lo k),?_⟩
  rw [←neg_le_neg_iff,←neg_mul]
  have aux (x z : ℤ) (hx : x*z ≤ f*D) : -q f ≤ q (-x)*q z := by
    rw [show q (-x)= -q x by simp [q,neg_div],neg_mul,neg_le_neg_iff]
    exact prod_hi hx
  exact corners p.neg r (aux _ _ w) (aux _ _ t) (aux _ _ u) (aux _ _ v)

lemma div (e f : ℤ) (p : Box x a b) (r : Box y c d)
    (h : decide (0<c ∧ e*c ≤ a*D ∧ e*d ≤ a*D ∧ b*D ≤ f*c ∧ b*D ≤ f*d) = true) :
    Box (x/y) e f := by
  obtain ⟨hc,l,i,j,k⟩ := of_decide_eq_true h
  have hy := r.pos (decide_eq_true hc)
  constructor
  · rw [le_div_iff₀ hy]
    rcases le_total 0 (q e) with he|he
    · exact (mul_le_mul_of_nonneg_left r.hi he).trans ((prod_hi i).trans p.lo)
    · exact (mul_le_mul_of_nonpos_left r.lo he).trans ((prod_hi l).trans p.lo)
  · rw [div_le_iff₀ hy]
    rcases le_total 0 (q f) with hf|hf
    · exact p.hi.trans ((prod_lo j).trans (mul_le_mul_of_nonneg_left r.lo hf))
    · exact p.hi.trans ((prod_lo k).trans (mul_le_mul_of_nonpos_left r.hi hf))

lemma abs (e f : ℤ) (p : Box x a b)
    (h : decide ((e≤0 ∨ e≤a ∨ e≤ -b) ∧ b≤f ∧ -a≤f) = true) : Box |x| e f := by
  obtain ⟨hl,hu,hv⟩ := of_decide_eq_true h
  constructor
  · rcases hl with h|h|h
    · exact (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) plus.le).trans (abs_nonneg _)
    · exact (ord h).trans (p.lo.trans (le_abs_self _))
    · exact (ord h).trans (p.neg.lo.trans (neg_le_abs _))
  · exact abs_le.mpr ⟨neg_le.mp (p.neg.hi.trans (ord hv)),p.hi.trans (ord hu)⟩
end Box

end PL01.Family.FineBounds
