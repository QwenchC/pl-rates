import Papers.ExcludeOptimum
/-! Paper II §12(ii). Explicit dependencies on the two external transcendence theorems. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Rates
variable {κ : Param} {a b c d e t z w x y r p l v K : ℝ}

lemma Deep.interior (H : Deep κ) (hd : d∈Ioo 0 (boundary κ)) (ha : IsAlgebraic ℚ d) :
    Transcendental ℚ (factor κ (1+d)^2) := by
  rcases le_total d (critical κ 0) with he|he
  · obtain ⟨hv,hw⟩ := lowSolve_spec κ hd.1 he
    rw [factor_low κ hd.1 he]
    exact H.low_value hv (by rwa [hw])
  obtain ⟨hz,hw⟩ := critSolve_spec κ he hd.2
  have hh := H.critical_value hz (hw.symm ▸ ha : IsAlgebraic ℚ (critical κ (critSolve κ d)))
  rwa [← factor_crit κ hz,hw] at hh

theorem transcendental_values (hlm : HermiteLindemann) (hgs : GelfondSchneider)
    (H : Interior p l) (hp : IsAlgebraic ℚ p) (hl : IsAlgebraic ℚ l)
    (he : ¬Accept (param H).K) :
    (∀ h : ℝ, IsAlgebraic ℚ h → 1<h → h<1+boundary (param H) → Transcendental ℚ (rate p l h)) ∧
    Transcendental ℚ (bestStep p l) ∧ Transcendental ℚ (rate p l (bestStep p l)) := by
  let κ := param H
  have hd : Deep κ :=
    ⟨⟨alg_div hp (isAlgebraic_one.sub hp),alg_div hl.neg (isAlgebraic_one.sub hl)⟩,he,hlm,hgs⟩
  have hs := (starStep_mem κ).1
  have hb : bestStep p l=starStep κ := by rw [bestStep,dite_eq_left H]
  rw [hb,rate_interior H (zero_lt_one.trans hs)]
  refine ⟨?_,hd.optimal_step,?_⟩
  · intro h hh h1 h2
    have hu := hd.interior (d:=h-1) ⟨sub_pos.mpr h1,by linarith⟩ (hh.sub isAlgebraic_one)
    rw [show 1+(h-1)=h by ring] at hu
    rwa [rate_interior H (zero_lt_one.trans h1)]
  rw [starStep,factor_crit _ (star_spec κ).1.le]
  exact hd.optimal_value

end PL01.Family.RealSigns.Rates
