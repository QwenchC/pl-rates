import Papers.BankIntegral
/-! Paper IV §12 and the all-horizon result. The high branch uses rational
Bernstein bounds proved on closed boxes and integrated by exact primitives. -/
open Set Real Filter
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β t z : ℝ} {F : Frame p ℓ}

theorem Frame.Spot.high_signs (D : F.Spot z) (hl : 3/4 ≤ ℓ) : F.HighSigns z := by
  constructor
  · intro B K e _ _
    exact Seed.Bank.round_budget (e.symm ▸ D) hl K
  intro B K e _
  exact Seed.Bank.line_budget (e.symm ▸ D) hl K

theorem Frame.Join.sharp_all (j : F.Join t) (hb : 0 < β) (N : ℕ) :
    IsGreatest (Outer.ratios p ℓ β N) (F.amp t β^(2*N)) :=
  j.sharp_except_high (fun hl _ hz => (j.spot (Ioo_subset_Icc_self hz)).high_signs hl.le) hb N

theorem Domain.sharp_all (D : Domain p ℓ) :
    ∃ (F : Frame p ℓ) (z : ℝ), F.Join z ∧
    ∀ β>0, ∀ N : ℕ, IsGreatest (Outer.ratios p ℓ β N) (F.amp z β^(2*N)) := by
  obtain ⟨F⟩ := D.start
  obtain ⟨z,hz,_⟩ := F.junction
  exact ⟨F,z,hz,fun _ h N => hz.sharp_all h N⟩

end PL01.Family.PG.Transfer
