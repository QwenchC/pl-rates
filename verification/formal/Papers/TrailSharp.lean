import Papers.TrailLimits
import Papers.TrailValues
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Trails

open Seeds Coin.Finite
open scoped Topology

theorem two_sharp : Accurate (fun p => finiteValue p 2 2) C₂ :=
  lower₂.squeeze upper₂ (bands.mono (fun _ h => ⟨h.lower,h.upper⟩))

theorem three_ceil : ∀ᶠ p in 𝓝[>] (0:ℝ),
    finiteValue p 3 2 ≤ curve (fun η => (Seeds.tri a₀ K₃ η).top) p :=
  bands.mono fun _ h => h.three_risk.trans_eq h.computed

end PL01.Family.Coin.Trails
