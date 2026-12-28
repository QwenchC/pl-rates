import Papers.CairnPole
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}
variable {G : Aim D}
namespace Speed
variable (T : Speed G)

def drive (x : ℝ) := quad (x/X) 0 ((T.size-x)/X) 0-T.push • pole
def axis (s : ℝ) := (1+T.gain*s^2) • pole
lemma gain_pos : 0<T.gain := G.rate.trans_lt T.raise
lemma speed_law (x : ℝ) : ⟪pole,T.drive x⟫=T.size/X^2-T.push/2 := by
  rw [drive,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,pole_sq,pole,dot_quad]
  ring

lemma drive_head (x : ℝ) :
    ⟪D.spike G.γ 0,T.drive x⟫=x-T.push := by
  rw [drive,inner_sub_right,real_inner_smul_right,pole_spike,spike_base,dot_quad]
  have := xp
  field_simp
  ring
lemma drive_tail (x : ℝ) : ⟪D.tail G.γ 0,T.drive x⟫= -T.push := by
  rw [drive,inner_sub_right,real_inner_smul_right,pole_tail,tail_base,dot_quad]
  ring

lemma drive_plane (i : D.Id) (x : ℝ) :
    ⟪D.plane G.γ 0 i,T.drive x⟫=(1-D.weight i)*x-T.push := by
  rw [plane,split,diff]
  simp only [zero_mul,zero_div,sub_zero,zero_pow (by norm_num : 2≠0),zero_smul,
    add_zero,inner_add_left,real_inner_smul_left,inner_sub_left,T.drive_head,T.drive_tail]
  ring

lemma drive_output (q r x : ℝ) :
    ⟪barrier G.γ 0 q r,T.drive x⟫=T.size-x-T.push := by
  rw [drive,inner_sub_right,real_inner_smul_right,pole_barrier,zero_barrier,dot_quad]
  have := xp
  field_simp
  ring

lemma oriented :
    ∀ᶠ s in 𝓝 (0:ℝ),∀ w : Base,1-G.γ*s^2≤⟪w,pole⟫ → 1≤⟪w,T.axis s⟫ := by
  have he : ContinuousAt (fun s : ℝ => T.gain-G.γ-G.γ*T.gain*s^2) 0 := by fun_prop
  have h₀ : 0<T.gain-G.γ-G.γ*T.gain*(0:ℝ)^2 := by simpa using sub_pos.mpr T.raise
  filter_upwards [he.eventually (lt_mem_nhds h₀)] with s h w hw
  rw [axis,real_inner_smul_right]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by have := T.gain_pos;positivity))
  change 0<T.gain-G.γ-G.γ*T.gain*s^2 at h
  linarith only [mul_nonneg (sq_nonneg s) h.le]
end Speed

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
