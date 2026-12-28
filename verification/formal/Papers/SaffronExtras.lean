import Papers.SaffronRoot
open Real Set Filter
noncomputable section
namespace PL01.Family.FineBounds
variable {x y : ℝ} {a b c d e f : ℤ}

namespace Box
lemma cube (z : Box (x^2*x) e f) :
    Box (x^3) e f := by
  rw [pow_succ];exact z

lemma root_of (e f : ℤ) (p : Box x a b) {r : ℝ} (hr : 0 ≤ r) (hr' : r^2=x)
    (h : decide (0≤e ∧ 0≤f ∧ e*e ≤ a*D ∧ b*D ≤ f*f) = true) :
    Box r e f := by
  have hx := root _ _ p h
  rwa [←hr',sqrt_sq hr] at hx
lemma ranged (p : Box x a b) (hl : 0 ≤ y) (hu : y ≤ x) : Box y 0 b :=
  ⟨by simpa [q] using hl,hu.trans p.hi⟩
end Box

end PL01.Family.FineBounds
