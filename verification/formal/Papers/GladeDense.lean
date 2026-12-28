import Papers.GladeComplete
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Ladder
variable {ι κ₀ : Type} [Fintype ι] [Fintype κ₀]
variable {f g ρ q v w u : ι → ℝ} {x y z c d b r s t e u₀' ℓ α m₁ : ℝ}

lemma earlier (hc : 0<c) (hy : y<H c) : ∃ z∈Ioo (0:ℝ) c,y<H z := by
  have h : ∀ᶠ z in 𝓝[<] c,y<H (max z 0) :=
    (OracleGame.cont_axis.continuousAt.eventually (lt_mem_nhds
      (by rwa [max_eq_left hc.le] : y<H (max c 0)))).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz,he⟩ := (h.and (Ioo_mem_nhdsLT hc)).exists
  exact ⟨z,he,by rwa [max_eq_left he.1.le] at hz⟩

lemma finance {A : Plan} (F : Valid z A) (ht : 0<A.root) (hz : z<c)
    (hy : y< score z A) :
    ∃ t>0,0<√A.T-2*t ∧
      y<L*√(√A.T-2*t)-(A.fee+8*t)-2*a*(A.α+2*t)+gain c A := by
  have hp := (pow_pos ht 4).trans_le F.bound
  have h₁ : A.root≤√(√A.T) := by
    have h := F.bound
    rw [show (4:ℕ)=2*2 by decide,pow_mul] at h
    exact Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le h)
  have h₂ : y<L*√(√A.T-2*0)-(A.fee+8*0)-2*a*(A.α+2*0)+gain c A := by
    simp only [mul_zero,add_zero,sub_zero,gain]
    rw [score,gain] at hy
    linarith only [hy,mul_le_mul_of_nonneg_left h₁ lp.le,
      mul_lt_mul_of_pos_left hz mpos]
  have hc : ContinuousAt (fun t : ℝ => L*√(√A.T-2*t)-(A.fee+8*t)-2*a*(A.α+2*t)+gain c A) 0 := by
    fun_prop
  obtain ⟨t,h₀,h,hv⟩ := ((hc.eventually (lt_mem_nhds h₂)).filter_mono nhdsWithin_le_nhds |>.and
    (Ioo_mem_nhdsGT (show 0<√A.T/2 by positivity))).exists
  exact ⟨t,h,by linarith only [hv],h₀⟩

theorem dense (hc : 0<c) (hy : y<H c) :
    ∃ n k : ℕ,∃ (J : Chart (Fin n) (Fin k)) (M : Book (Fin n) (Fin k)),
      M.Sound J c ∧ y<M.reward c J := by
  obtain ⟨z,hz,he⟩ := earlier hc hy
  obtain ⟨A,F,h⟩ := attained hz.1.le
  have hp := Mean.pos_root F hz.1.le h
  obtain ⟨t,ht,hh,hw⟩ := finance F hp hz.2 (he.trans_eq h.symm)
  obtain ⟨D,hc',hD,h₁,h₂,h₃,h₄⟩ := small_deck F hz.1.le (sq_sqrt F.t)
    (b:=√A.T-t) ⟨by linarith only [hh,ht],sub_lt_self _ ht⟩ ht ht
  let G : Alignment (Fin (Fintype.card D.Z)) (Fin (Fintype.card D.Ord)) D :=
    ⟨(Fintype.equivFin _).symm,(Fintype.equivFin _).symm⟩
  refine ⟨_,_,G.chart,G.book (√A.T-2*t) (2*t),G.legal (by rw [hc'];exact hz.2)
    ⟨hh,by rw [h₃];linarith⟩ (by rw [h₄];linarith),?_⟩
  rw [G.income,Deck.cost,h₁,h₂,hD]
  linarith only [hw]

end PL01.Family.Coin.Noise.Compute
