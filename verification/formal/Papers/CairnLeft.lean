import Papers.CairnOrigin
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}
open Trails Interp
variable {F : Smooth Hidden.Base} {G : Aim D}

lemma wide (D : Deck) (hp : 0<D.amplitude γ s) (hl : l≤0) :
    ‖D.spike γ s‖≤‖D.spike γ s-l • e₀‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,real_inner_smul_right,D.spike_axis]
  linarith only [sq_nonneg ‖l • e₀‖,mul_nonpos_of_nonpos_of_nonneg hl hp.le]

lemma Aim.left_read (h : G.Ready δ s) (hp : 0<D.amplitude G.γ s)
    (u : Solution (G.cloud δ s) F) (hl : l≤0) :
    F.g (δ • l • e₀)= -(δ • (D.spike G.γ s-l • e₀)) := by
  let A := D.spike G.γ s
  have ha : Trails.origin A∈G.menu s := Or.inl ⟨D.head,(D.head_support _ _).symm⟩
  have hn : ⟪e₀,A⟫=D.amplitude G.γ s := by rw [real_inner_comm];exact D.spike_axis _ _
  have hw : Support (G.cloud δ s) 0 (δ • A,Trails.level (δ^2) (EA A))
      (δ • l • e₀-δ • A) := by
    rintro _ ⟨t,χ,b,hχ,hb,rfl⟩
    have he := hχ.cut _ hb A (EA A+⟪A,A⟫) ha
    have hh := hχ.side b hb
    rw [startPoint,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq,norm_e₀,one_pow,mul_one] at hh
    have hi : ⟪e₀,A⟫≤⟪e₀,χ b⟫ := by rw [hn];exact le_of_mul_le_mul_left hh hp
    simp only [zero_smul,add_zero,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,Trails.level]
    unfold Trails.level at he
    linarith only [he,mul_nonpos_of_nonpos_of_nonneg hl
      (mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hi))]
  have hv := (u.hit (G.head_read h).tip _ hw).2
  rw [hv]
  module

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
