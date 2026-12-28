import Papers.CairnIncome
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}

variable {c : ℝ}
theorem finite_gain (hc : 0≤c) (he : 0<μ) (hy : y<H c) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ ε,(c+μ)*s^2<ε → y*s^2≤K-game s ε := by
  obtain ⟨A,F,ht,γ,hg,hu⟩ := available hc hy
  obtain ⟨D,G,hd,hx,_,h₀,h₁⟩ := aim_exists hc F ht he hg hu
  filter_upwards [G.guaranteed h₀,(G.small_cost h₁).filter_mono nhdsWithin_le_nhds]
    with s h hh ε hε
  have hi := h ε (by rwa [hd,hx])
  linarith only [hi,hh]

lemma flat_income (hy : y<Noise.slope) :
    ∃ A,Valid 1 A ∧ 0<A.T ∧ y< income 1 A 0 := by
  obtain ⟨_,⟨R,F,rfl⟩,hh⟩ := exists_lt_of_lt_csSup (show rates.Nonempty from
    ⟨_,_,short_sample,rfl⟩) hy
  obtain ⟨V,hV,ht⟩ := extend_value F
  have he := hh.trans_le ht
  let t := (V.val-y)/(ideal 0).fee
  have h₀ : 0<(ideal 0).fee := by
    change 0<(1-a)*Noise.S
    exact mul_pos (sub_pos.mpr au) spos
  have hp : 0< t := div_pos (sub_pos.mpr he) h₀
  let s := t/2
  have hs : 0< s := half_pos hp
  have hf := ideal_ok (c:=0) le_rfl (by
    simp only [Noise.bill,zero_mul];exact div_nonneg (mul_nonneg (sub_nonneg.mpr au.le) spos.le) (by norm_num))
  have hu := conic hf (Long_valid hV) le_rfl zero_le_one hs.le zero_le_one le_rfl
    (by simpa [Ray.plan] using mul_nonneg hs.le hf.t)
  rw [mul_zero,one_mul,zero_add] at hu
  refine ⟨_,hu,?_,?_⟩
  · simp only [Noise.mix,ideal,Ray.plan,mul_zero,add_zero]
    exact mul_pos hs (pow_pos rpos _)
  have hm : 2*s*(ideal 0).fee=V.val-y := by
    rw [show 2*s=t by unfold s;ring]
    unfold t
    exact div_mul_cancel₀ _ h₀.ne'
  simp only [Noise.mix,ideal,income,Ray.plan,gain,mul_zero,add_zero,zero_mul,zero_add,
    one_mul,sub_zero] at hm ⊢
  unfold Ray.val at he hm
  linarith only [he,hm]

theorem distant_gain (he : 0<μ) (hy : y<Noise.slope) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ η∈Ioc (0:ℝ) s,∀ ε,(1+μ)*s^2<ε → y*s^2≤K-game η ε := by
  obtain ⟨A,F,ht,hu⟩ := flat_income hy
  have hp : 0<√(a*√A.T/W) := by have := ap;have := wp;positivity
  obtain ⟨D,G,hd,hx,hg,_,h₁⟩ := aim_exists zero_le_one F ht he ⟨le_rfl,hp⟩ hu
  filter_upwards [G.very_noisy hg,(G.small_cost h₁).filter_mono nhdsWithin_le_nhds]
    with s h hh η hη ε hε
  have hi := h η hη ε (by rwa [hd,hx])
  linarith only [hi,hh]

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
