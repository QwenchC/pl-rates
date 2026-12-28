import Papers.CairnUniform
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}

variable (D)

def ceiling (γ s : ℝ) (ρ : D.Id → ℝ) :=
  Trails.EA (D.spike γ s)-⟪D.reply γ s ρ,D.reply γ s ρ-D.spike γ s⟫
def floor (γ s : ℝ) (ρ : D.Id → ℝ) :=
  Trails.EA (D.spike γ s)-s^2*D.cost-⟪D.tail γ s,D.reply γ s ρ-D.spike γ s⟫

lemma level_low (γ s : ℝ) (hl : D.Run γ s l ρ) : D.floor γ s ρ≤D.level γ s l ρ := by
  rw [level]
  have h := hl.test D.last
  conv_rhs at h => rw [dual,D.last_slow,D.last_plane,lift,inner_sub_right,inner_add_right,real_inner_smul_right,
    show ⟪D.tail γ s,e₀⟫=0 from quad_e₀ _ _ _ _]
  rw [floor,inner_sub_right]
  linarith only [h]

lemma axial (γ s : ℝ) (ρ : D.Id → ℝ) :
    ⟪D.reply γ s ρ,e₀⟫=(1-D.track s ρ)*D.amplitude γ s := by
  simp only [reply,diff,inner_add_left,real_inner_smul_left,side,inner_sub_left,
    spike_axis,tail,balance,push,quad_e₀];ring

lemma level_high (γ s : ℝ) (hl : D.Run γ s l ρ) (hs : 0≤ s) (hp : 0≤D.amplitude γ s) :
    D.level γ s l ρ≤D.ceiling γ s ρ := by
  have ht : D.track s ρ≤1 :=
    (sub_le_self _ (div_nonneg (mul_nonneg hs (D.clock_mem hl.prob).1) mp.le)).trans
      (D.avg_weight hl.prob).2
  have hx := mul_nonneg hl.input (mul_nonneg (sub_nonneg.mpr ht) hp)
  rw [level,hl.balance,ceiling,lift,inner_sub_right,inner_add_right,real_inner_smul_right,
    D.axial,inner_sub_right]
  linarith only [hx,mul_nonneg (sq_nonneg s) hl.charge_nn]

lemma ceiling_zero (γ : ℝ) (ρ : D.Id → ℝ) : D.ceiling γ 0 ρ<0 := by
  rw [ceiling,D.spike_base,D.zero_reply,Trails.EA,inner_sub_right,dot_quad,dot_quad,dot_quad]
  linarith only [sq_nonneg ((D.b₀ ρ-1/2)*X),sq_nonneg (D.b₀ ρ*Y),sq_pos_of_pos xp]

lemma amp_positive (γ : ℝ) : ∀ᶠ s in 𝓝 (0:ℝ),0<D.amplitude γ s := by
  have hc : Continuous (D.amplitude γ) := by unfold amplitude;fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds (show 0<D.amplitude γ 0 by simpa [amplitude] using xp))

lemma heights (γ : ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ l ρ,D.Run γ s l ρ →
      D.level γ s l ρ≤0 ∧ 1/2≤1+s^3*D.level γ s l ρ := by
  have H := isCompact_stdSimplex ℝ D.Id
  have h₁ := strict_region (f:=D.ceiling γ) (g:=fun _ _ => 0) H
    (by unfold ceiling Trails.EA;fun_prop) continuous_const (fun _ _ => D.ceiling_zero _ _)
  have h₂ := strict_region (f:=fun _ _ => 1/2) (g:=fun s ρ => 1+s^3*D.floor γ s ρ) H
    continuous_const (by unfold floor Trails.EA;fun_prop) (by intro;norm_num)
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds,
    (D.amp_positive γ).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s he hh hp hs l ρ hl
  have ht := mem_Ioi.mp hs
  exact ⟨(D.level_high γ s hl ht.le hp.le).trans (he _ hl.prob).le,
    (hh _ hl.prob).le.trans (by gcongr;exact D.level_low _ _ hl)⟩

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
