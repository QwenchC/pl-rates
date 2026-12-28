import Papers.GladeTurn
open Real Set Filter Finset
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Ladder
variable {ι κ₀ : Type} [Fintype ι] [Fintype κ₀]
variable {f g ρ q v w u : ι → ℝ} {x y z c d b r s t e u₀' ℓ α m₁ : ℝ}

namespace Alignment
variable {D : Deck} (F : Alignment ι κ₀ D)
variable {p : ι ⊕ κ₀ → ℝ} {M : Book ι κ₀} {J : Chart ι κ₀}

omit [Fintype ι] [Fintype κ₀] in
lemma barrier (hz : D.S.c<c) (_hb : b∈Icc (0:ℝ) 1) :
    (F.book d e).barrier c b≤(F.book d e).barrier D.S.c b := by
  have hw : b*Y ≤ √(b^2*Y^2+(1-b)^2*X^2) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow];exact le_add_of_nonneg_right (by positivity)
  unfold Book.barrier
  apply mul_le_mul_of_nonneg_left _ (mul_pos ap xp).le
  linarith only [mul_nonneg (sub_nonneg.mpr hz.le) (sub_nonneg.mpr hw)]

lemma legal (hz : D.S.c<c) (hd : d∈Ioo (0:ℝ) D.S.goal) (he : D.ε<e) :
    (F.book d e).Sound F.chart c := by
  have hc := D.S.cp.trans_lt hz
  have hf : F.left F.chart.far=⟨_,D.chain.left⟩ := by simp [chart]
  have h₀ : (F.book d e).time F.chart.far=0 := by
    rw [book];dsimp only;rw [hf];exact D.last_time
  have h₁ : (F.book d e).P F.chart.B=0 := by
    rw [book];dsimp only;rw [F.far];exact D.zero_pt.1
  have h₂ : (F.book d e).R F.chart.B=0 := by
    rw [book];dsimp only;rw [F.far];exact D.zero_pt.2.1
  refine ⟨hc,hd.1,D.ep.trans he,D.S.valid.extra,
    D.S.valid.disk.trans_lt ((sq_lt_sq₀ D.S.cp hc.le).mpr hz),
    fun i => (D.positive (F.tag i)).1,fun i => (D.positive (F.tag i)).2,h₀,h₁,h₂,?_,?_⟩
  · intro b hb p hp hh
    exact (F.barrier hz hb).trans_lt (F.ordinary he hb hp hh)
  intro x hx ρ hp hh
  rcases hx.2.eq_or_lt with h|h
  · subst x
    exact F.edge d e (D.ep.trans he) hp hh
  exact F.active hd.2 he ⟨hx.1,h⟩ hp hh

omit [Fintype ι] [Fintype κ₀] in
lemma income (d e c : ℝ) :
    (F.book d e).reward c F.chart=
      L*√d-(D.cost+2*e)-2*a*(D.S.data.α+e)+gain c D.S.data := by
  rw [Book.reward,Book.fee,book]
  dsimp only
  rw [F.far,D.zero_pt.2.2,gain]
  ring
end Alignment

end PL01.Family.Coin.Noise.Compute
