import Papers.ReedCertificate
import Papers.BankSharp
/-! Paper IV §10. The closed-arc solution discharges LowSigns itself. Together
with §12 this gives the two interval certificates in the original reduction. -/
open Set
noncomputable section
namespace PL01.Family.PG.Transfer
open Seed.Mirror Seed.Mirror.Weave Seed.Mirror.Reed
variable {ℓ p β t z : ℝ} {F : Frame p ℓ}

theorem Frame.Spot.low_signs (D : F.Spot z) (hl : ℓ≤3/4) : F.LowSigns z := by
  constructor
  · intro B K e _ _
    obtain ⟨T,hT,_⟩ := both_radial (radialScope (e.symm ▸ D) hl K)
    exact ⟨T,hT⟩
  intro B K e _
  exact ⟨target B 1,riccati (straightScope (e.symm ▸ D) hl K)⟩

theorem Frame.Join.all_checks (J : F.Join t) : F.Checks t := by
  intro z hz
  have D := J.spot (Ioo_subset_Icc_self hz)
  rcases le_total ℓ (3/4) with h|h
  · exact Or.inl ⟨h,D.low_signs h⟩
  exact Or.inr ⟨h,D.high_signs h⟩

theorem Frame.Join.sharp_by_checks (J : F.Join t) (hb : 0<β) (N : ℕ) :
    IsGreatest (Outer.ratios p ℓ β N) (F.amp t β^(2*N)) := J.full J.all_checks hb N

end PL01.Family.PG.Transfer
