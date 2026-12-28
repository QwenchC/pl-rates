import Papers.MeanTail
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}

lemma ok_of_le (hz : 0≤z) (he : M.target z≤M.gain p+ε*(1+z)) :
    M.Ok ε z p := by
  have h : 0<1+z := by positivity
  rw [Menu.Ok,sub_le_comm,← mul_sub,mul_comm _ (M.target z-M.gain p),
    ← mul_div_assoc,mul_one,div_le_iff₀ h]
  linarith only [he]

lemma kept_all (ht : Menu.Within s J) : M.kept s ⊆ M.all := by
  rintro p (h|⟨i,hi,rfl⟩)
  · exact Or.inl h
  exact M.mem (ht i hi).1

variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}
namespace Prepared
variable (F : Prepared M)
include F

lemma beyond (he : 0<ε) :
    ∃ k : ℝ, 1≤k ∧ ∀ z≥k,∀ p∈closedConvexHull ℝ M.all,idx p≤z → M.Ok ε z p := by
  obtain ⟨b,hb,h⟩ := F.variance (half_pos he)
  let g (p : Label) := price p+M.α*idx p-(recession M-ε/2)*idx p+b
  have hg : Aff g := by
    refine ⟨by unfold g;fun_prop,?_⟩
    intro r s a b' hab
    have hp : price (a • r+b' • s)=a*price r+b'*price s := rfl
    unfold g
    rw [hp,idx_aff.mix _ _ _ _ hab]
    linear_combination -b*hab
  have dg (p : Label) (hp : p∈M.all) : 0≤g p := by
    have hv := (F.target_band (F.nn hp)).1.trans (F.goal p hp)
    rw [Menu.gain] at hv
    have hk := mul_le_of_le_one_left (sq_nonneg (radius p)) (show β≤1 by rw [β];linarith only [au])
    unfold g
    linarith only [hv,hk,h p hp]
  refine ⟨max 1 ((a*X*M.c*Y+b)/(ε/2)),le_max_left _ _,?_⟩
  intro z hz p hp hu
  obtain ⟨hz₁,hz₂⟩ := max_le_iff.mp hz
  have hn := zero_le_one.trans hz₁
  have he₁ := (div_le_iff₀ (half_pos he)).mp hz₂
  have he₂ := mul_le_mul_of_nonpos_left hu (show recession M-ε/2≤0 by linarith only [F.nonpos,he])
  have h₁ := hg.support dg hp
  unfold g at h₁
  apply ok_of_le hn
  unfold Menu.gain
  linarith only [he₁,he₂,h₁,(F.target_band hn).2,he,mul_nonneg bp.le (sq_nonneg (radius p))]

/-- Uniform weighted comparison for every sufficiently large cutoff, every
sufficiently rich finite grid and every cost minimizer. -/
theorem average (he : 0<ε) :
    ∃ k : ℝ, 1≤k ∧ ∀ J≥k,∃ s : Finset ℚ, Menu.Within s J ∧
    ∀ t : Finset ℚ, s ⊆ t → Menu.Within t J → ∀ z≥0,∀ p,M.Optimal t z p → M.Ok ε z p := by
  obtain ⟨k,hk,h⟩ := F.beyond he
  refine ⟨k,hk,?_⟩
  intro J hJ
  obtain ⟨s,hs,hr⟩ := F.finite_slab ((zero_le_one.trans hk).trans hJ) he
  refine ⟨s,hs,?_⟩
  intro t hst ht z hz p hp
  rcases le_total z J with e|e
  · apply ok_of_le hz
    linarith only [hr t hst ht z ⟨hz,e⟩ p hp,mul_nonneg he.le hz]
  exact h z (hJ.trans e) p (hull_mono (kept_all ht) hp.1) hp.2.1
end Prepared

end PL01.Family.Coin.Noise.Mean
