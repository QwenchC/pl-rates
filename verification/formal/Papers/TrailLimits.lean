import Papers.TrailAsymptotic
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Trails

open Asymptotics Seeds
open scoped Topology

lemma Accurate.squeeze {f g h : ℝ → ℝ} {C : ℝ} (hf : Accurate f C) (hh : Accurate h C)
    (ht : ∀ᶠ p in 𝓝[>] (0:ℝ), f p ≤ g p ∧ g p ≤ h p) : Accurate g C := by
  unfold Accurate at *
  obtain ⟨k,hk,hl⟩ := hf.exists_pos
  obtain ⟨j,hj,hu⟩ := hh.exists_pos
  apply isBigO_iff.mpr
  refine ⟨k+j,?_⟩
  filter_upwards [ht,hl.bound,hu.bound] with p h₁ h₂ h₃
  simp only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg p)] at h₂ h₃ ⊢
  exact abs_le.mpr ⟨by linarith only [h₁.1,(abs_le.mp h₂).1,mul_nonneg hj.le (sq_nonneg p)],
    by linarith only [h₁.2,(abs_le.mp h₃).2,mul_nonneg hk.le (sq_nonneg p)]⟩

lemma radical₂ : (forTwo a₀ K₂ 0).c₀=K₂^2/W a₀ := by
  have h := W_pos
  unfold Warp.c₀ forTwo
  dsimp only
  have hp:=k₂pos
  have ha:=a_pos
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  field_simp
  linear_combination 4*W a₀^2*a_sq - k₂cube

lemma L₂limit : (shortKit a₀ K₂ 0).coeff=C₂ := by
  change 4*W a₀^2*(forTwo a₀ K₂ 0).c*(forTwo a₀ K₂ 0).ρ-(forTwo a₀ K₂ 0).ell₂=C₂
  unfold Warp.ell₂ Warp.m Warp.ρ Warp.c
  rw [radical₂]
  simp only [forTwo, mul_zero, sub_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero, div_one,mul_one,C₂]
  have hw := W_pos
  field_simp
  linear_combination -4*K₂^2*a_sq

lemma lower₂ : Accurate (curve fun η => (shortKit a₀ K₂ η).coeff) C₂ := by
  rw [←L₂limit]
  apply series_bound (f:=fun η => (shortKit a₀ K₂ η).coeff)
  simp only [Kit.coeff,shortKit,forTwo,Warp.ell₂,Warp.m,Warp.ρ,Warp.c,Warp.c₀]
  have hw := W_pos
  fun_prop (disch:=simp [hw.ne'])

end PL01.Family.Coin.Trails
