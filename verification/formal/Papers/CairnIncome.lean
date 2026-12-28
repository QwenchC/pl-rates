import Papers.CairnExpansion
open Real Set Filter Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
open Hidden
variable {D : Deck} {ρ : D.Id → ℝ} {I J : D.Id}
variable {γ α μ ν s r q t u v w z x y ε δ b d l h η : ℝ} {U V Y₀ : Base}

variable {A : Plan} {c : ℝ}

def income (c : ℝ) (A : Plan) (γ : ℝ) := 4*W^2*γ+gain c A-2*a*A.α-A.fee

lemma aim_exists (hc : 0≤c) (F : Valid c A) (ht : 0<A.T)
    (he : 0<ε) (hg : γ∈Ico (0:ℝ) √(a*√A.T/W))
    (hy : y< income c A γ) :
    ∃ (D : Deck) (G : Aim D),D.S.c=c ∧ G.ξ=ε ∧ G.γ=γ ∧
      G.γ<√(a*G.δ/W) ∧ y<G.benefit := by
  have ha := ap
  have hw := wp
  have hx := xp
  have hd : γ^2*W/a<√A.T := by
    rw [div_lt_iff₀ ha,mul_comm _ a,←lt_div_iff₀ hw]
    exact ((sq_lt_sq₀ hg.1 (sqrt_nonneg _)).mpr hg.2).trans_eq (sq_sqrt (by positivity))
  obtain ⟨u,hu,he'⟩ := exists_between hd
  obtain ⟨v,hv,hv'⟩ := exists_between he'
  have hp : 0<u := lt_of_le_of_lt (by positivity) hu
  let ν := (income c A γ-y)/10
  have hn : 0<ν := div_pos (sub_pos.mpr hy) (by norm_num)
  have hv₀ := mul_pos (mul_pos he ha) hx
  obtain ⟨D,h₀,h₁,h₂,h₃,h₄,h₅⟩ := small_deck F hc (sq_sqrt ht.le)
    (b:=v) ⟨hp.trans hv,hv'⟩ hn (half_pos hv₀)
  obtain ⟨Q⟩ := boxed D
  let G : Aim D := ⟨Q,γ,u,ε,ν,hg.1,⟨hp,by rwa [h₄]⟩,he,by rw [h₅];exact half_lt_self hv₀,hn⟩
  refine ⟨D,G,h₀,rfl,rfl,?_,?_⟩
  · change γ<√(a*u/W)
    rw [←sq_lt_sq₀ hg.1 (sqrt_nonneg _),sq_sqrt (by positivity),lt_div_iff₀ hw]
    rw [div_lt_iff₀ ha] at hu
    exact hu.trans_eq (mul_comm _ _)
  simp only [G,Aim.benefit,h₀,h₁,cost,h₂,h₃,ν,income]
  unfold income at hy
  linarith only [hy]

lemma available (hc : 0≤c) (h : y<H c) :
    ∃ A,Valid c A ∧ 0<A.T ∧ ∃ γ∈Ico (0:ℝ) √(a*√A.T/W),y< income c A γ := by
  obtain ⟨A,F,hh⟩ := attained hc
  have hp := Mean.pos_root F hc hh
  have ht := (pow_pos hp 4).trans_le F.bound
  have hu : A.root≤√(√A.T) := by
    have e := F.bound
    rw [show (4:ℕ)=2*2 by decide,pow_mul] at e
    exact Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le e)
  let γ := √(a*√A.T/W)
  have hn : 0<γ := by have := ap; have := wp; unfold γ;positivity
  have he : 4*W^2*γ=Noise.L*√(√A.T) := by
    rw [Noise.L,mul_assoc (4*W^2),←Real.sqrt_mul (div_nonneg ap.le wp.le),div_mul_eq_mul_div]
  have hy : y< income c A γ := by
    rw [income,he]
    rw [←hh,Noise.score] at h
    linarith only [h,mul_le_mul_of_nonneg_left hu lp.le]
  have hv : ContinuousAt (income c A) γ := by unfold income;fun_prop
  obtain ⟨u,hu,h₀⟩ := ((hv.eventually (lt_mem_nhds hy)).filter_mono nhdsWithin_le_nhds
    |>.and (Ioo_mem_nhdsLT hn)).exists
  exact ⟨A,F,ht,u,⟨h₀.1.le,h₀.2⟩,hu⟩

end PL01.Family.Coin.Noise.OracleGame.Ladder.Deck
