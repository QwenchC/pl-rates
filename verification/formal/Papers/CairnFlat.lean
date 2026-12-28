import Papers.CairnSupport
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}
namespace Aim
variable (G : Aim D)

lemma direct (hg : G.γ=0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ l ρ,D.Run G.γ s l ρ → ∀ δ,0<δ → δ^2≤ s^3 → G.ready δ s l ρ := by
  filter_upwards [D.heights G.γ,(D.amp_positive G.γ).filter_mono nhdsWithin_le_nhds,
    G.out_nonneg,self_mem_nhdsWithin] with s he hp ho hs l ρ H δ hd hδ
  have hb := mem_Ioi.mp hs
  have ht := (he l ρ H).1
  have hm : Trails.level (δ^2) (D.level G.γ s l ρ)∈Icc (0:ℝ) 1 := by
    rw [Trails.level]
    refine ⟨?_,add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ht)⟩
    linarith only [mul_le_mul_of_nonpos_right hδ ht,(he l ρ H).2]
  have hv : 0≤⟪D.startPoint G.γ s,pole⟫ := by
    rw [startPoint,real_inner_smul_left,pole,e₀_quad]
    exact mul_nonneg hp.le (one_div_pos.mpr xp).le
  have h := Trails.flat (sq_pos_of_pos hd) hm pole_sq.le hv
  refine G.prepare H hp.le h ?_ ?_
  · intro i
    have h₁ := D.pole_plane G.γ hb.le i
    rw [show 1-G.γ*s^2=1 by rw [hg,zero_mul,sub_zero]] at h₁
    exact ⟨h₁,sub_nonneg.mp (H.nn i),by rw [inner_zero_right];exact H.nn i⟩
  intro w hw
  have h₂ := ho l ρ H w hw
  refine ⟨?_,sub_nonneg.mp h₂,by rw [inner_zero_right];exact h₂⟩
  change 1≤⟪barrier G.γ s w.1 w.2,pole⟫
  rw [pole_barrier,hg,zero_mul,sub_zero]
end Aim

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
