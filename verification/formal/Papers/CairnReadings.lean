import Papers.CairnHeight
import Papers.CairnProject
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}

structure Aim (D : Deck) where
  box : Box D
  γ : ℝ
  δ : ℝ
  ξ : ℝ
  toll : ℝ
  rate : 0≤γ
  point : δ∈Ioo (0:ℝ) D.S.goal
  extra : 0<ξ
  small : D.ε<ξ*a*X
  pos : 0< toll

namespace Aim
variable (G : Aim D)

def sees (s : ℝ) (ρ : D.Id → ℝ) :=
  ∃ w∈G.box.arena,|D.projection G.γ s w.1 w.2 ρ|<
    (D.S.c+G.ξ)*‖barrier G.γ s w.1 w.2‖*‖D.reply G.γ s ρ‖

lemma near (h : Prob ρ) (ht : D.worked ρ) :
    ∀ᶠ z in 𝓝 ((0:ℝ),ρ),G.sees z.1 z.2 := by
  let q := D.qVal ρ
  let r := D.rVal ρ
  let f := fun z : ℝ × (D.Id → ℝ) => |D.projection G.γ z.1 q r z.2|
  let g := fun z : ℝ × (D.Id → ℝ) =>
    (D.S.c+G.ξ)*‖barrier G.γ z.1 q r‖*‖D.reply G.γ z.1 z.2‖
  have h₁ : Continuous f := by unfold f projection partA partB Rbar avg;fun_prop
  have h₂ : Continuous g := by unfold g;fun_prop
  have h₃ : f (0,ρ)<g (0,ρ) := by
    simp only [f,g,D.project_zero,norm_barrier,D.norm_reply]
    exact angular h ht G.small
  exact (h₁.continuousAt.eventually_lt h₂.continuousAt h₃).mono
    fun z hz => ⟨(q,r),G.box.inside h,hz⟩

lemma readings :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ l ρ,D.Run G.γ s l ρ →
      (∃ w∈G.box.arena,|⟪barrier G.γ s w.1 w.2,D.reply G.γ s ρ⟫|<
        ((D.S.c+G.ξ)*s^2)*‖barrier G.γ s w.1 w.2‖*‖D.reply G.γ s ρ‖) ∧
      G.δ*s<D.inFee G.γ s l ρ+M*(1-D.b₀ ρ)+s*D.clock ρ := by
  filter_upwards [(D.sample G.γ).uniform G.point.2 (fun _ hp h => G.near hp h),
    self_mem_nhdsWithin] with s hv hs l ρ H
  have h := mem_Ioi.mp hs
  obtain ⟨⟨w,hw,he⟩,hk⟩ := hv _ _ (H.active h) (H.value_le h)
  refine ⟨⟨w,hw,?_⟩,?_⟩
  · rw [D.project,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_lt_mul_of_pos_left he (sq_pos_of_pos h)).trans_eq (by ring)
  rw [H.a_eq h]
  rw [Sample.combined] at hk
  linarith only [hk]

lemma positive : 0<D.S.c+G.ξ := add_pos_of_nonneg_of_pos D.S.cp G.extra

lemma first :
    ∀ᶠ s in 𝓝[>] (0:ℝ),
      ‖D.startPoint G.γ s-D.spike G.γ s‖≤(D.S.c+G.ξ)*s^2*‖D.spike G.γ s‖ := by
  have h : Continuous (fun s => (D.S.c+G.ξ)*‖D.spike G.γ s‖) := by fun_prop
  have hb : D.S.c*X<(D.S.c+G.ξ)*‖D.spike G.γ 0‖ := by
    rw [D.spike_base]
    simp only [quad,zero_smul,add_zero,norm_smul,norm_e₀,Real.norm_eq_abs,abs_of_pos xp]
    linarith only [mul_pos G.extra xp]
  filter_upwards [((h.continuousAt (x:=0)).eventually (lt_mem_nhds hb)).filter_mono
    nhdsWithin_le_nhds] with s he
  have h₀ := D.S.cp
  have h₁ := xp
  have h₂ := G.positive
  apply le_of_sq_le_sq _ (by positivity)
  rw [D.first_gap]
  have ht := pow_le_pow_left₀ (mul_nonneg h₀ h₁.le) (le_of_lt he) 2
  linarith only [mul_le_mul_of_nonneg_left D.S.valid.disk (show 0≤ s^4*X^2 by positivity),
    mul_le_mul_of_nonneg_left ht (show 0≤ s^4 by positivity)]
end Aim

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
