import Papers.MirrorMix
import Papers.MirrorOrigin
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
namespace Forms

/-- Two tangent bounds, according to which initial constraint is active. -/
lemma fort (hdp : 0<d) (ht : 0< t) (hg : 0<g) (hn : 0<k) (hs : 0≤ s) (ho : 0<o)
    (h₀ : d*t/2≤o)
    (h₁ : 2*t*a*o ≤ g*k*s)
    (h₂ : g*(t*d-(1+t^2)*o)+2*t^2*a*o ≤ t*g*k*s) :
    2*(d/k*t^2)*a/(g*(1+t^2))≤ s ∨ d/k*(1-t^2)/2+d/k*t^2*a/g≤ s := by
  rcases le_total (g*(1+t^2)) (2*t^2*a) with h|h
  · right
    have := sub_nonneg.mpr h
    have hh := mul_le_mul_of_nonneg_left h₀ this
    have he : d*g*(1-t^2)+2*d*t^2*a≤2*s*g*k := by
      apply le_of_mul_le_mul_left _ ht
      linarith only [h₂,hh]
    field_simp
    linarith only [he]
  left
  have e : 2*d*t^2*a≤g*k*s*(1+t^2) := by
    rcases le_total (d*t) ((1+t^2)*o) with hd|hd
    · apply le_of_mul_le_mul_left _ ho
      linarith only [mul_le_mul_of_nonneg_left hd (show 0≤g*k*s by positivity),
        mul_le_mul_of_nonneg_left h₁ (show 0≤d*t by positivity)]
    apply le_of_mul_le_mul_left _ ht
    linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr h),
      mul_le_mul_of_nonneg_left h₂ (show 0≤1+t^2 by positivity)]
  field_simp
  linarith only [e]

end Forms
end PL01.Family.PG.Transfer.Seed.Mirror
