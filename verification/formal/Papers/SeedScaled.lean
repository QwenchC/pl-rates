import Papers.SeedCancel
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Seeds
variable {q : Plan} {c : Core} {G : ℝ}

variable {j : Jet}
namespace Scales
variable (s : Scales q c G j)
include s

lemma cost₀ (g : Good q) : d₀ q c G=q.t^3*j.f₀ q := by
  rw [d₀,Jet.f₀,Plan.extra₀,s.ra,s.rha,s.rhb,s.rhc,s.rhh,s.D,s.width]
  simp only [weight,abs_mul,abs_pow,abs_of_pos g.t.1]
  ring

lemma cost₁ (g : Good q) : d₁ q c=q.t^2*j.f₁ q := by
  rw [d₁,Jet.f₁,Plan.extra₁,s.rp,s.rb,s.rc,s.rhp,s.width]
  simp only [weight,abs_mul,abs_pow,abs_of_pos g.t.1]
  ring

lemma cost₂ (g : Good q) : d₂ q=q.t*j.f₂ q := by
  rw [d₂,Jet.f₂,s.rpp,abs_mul,abs_of_pos g.t.1]

lemma reserve (g : Good q) {R : ℝ} (h : q.cost=q.t^3*R)
    (high : q.t*j.f₂ q ≤ 0.001)
    (cross : j.f₁ q+2*1.708*j.f₂ q ≤ 9.26)
    (low : j.f₀ q+1.708*j.f₁ q+1.708^2*j.f₂ q+0.06 ≤ R) :
    Reserve q c G := by
  constructor
  · rw [s.cost₂ g];exact high
  · rw [s.cost₁ g,s.cost₂ g]
    linarith only [mul_le_mul_of_nonneg_left cross (sq_nonneg q.t)]
  · rw [s.cost₀ g,s.cost₁ g,s.cost₂ g,h]
    linarith only [mul_le_mul_of_nonneg_left low (pow_nonneg g.t.1.le 3)]

end Scales

end PL01.Family.Coin.Seeds
