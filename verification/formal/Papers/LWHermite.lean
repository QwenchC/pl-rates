import Papers.LocalInputs
import Papers.LWBasic

/-! II §12. The integer formulation of Hermite–Lindemann is equivalent to the
rational-algebraicity formulation used by the rate functions. -/
namespace PL01.Family.RealSigns.Rates

theorem hermite : HermiteLindemann := by
  intro z hz ha h
  exact Complex.transcendental_exp hz
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr ha)
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr h)

theorem flat_algebraic {p : ℝ} (H : Interior p 0) (hp : IsAlgebraic ℚ p) : Claim H :=
  flat_only H hp hermite
end PL01.Family.RealSigns.Rates
