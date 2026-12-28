import Papers.GladeAlign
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

lemma single (hm : M.Position J b p) (hb : 0<b) (i : ι ⊕ κ₀) (hi : J.idx i≤1/b-1) :
    M.innerCost b p≤M.value b i := by
  cases i with
  | inl i => exact hm.2.1 i
  | inr i =>
    have he := hm.2.2 i
    have hz : b*(J.loc i:ℝ)≤1-b := by
      change (J.loc i:ℝ)≤1/b-1 at hi
      linarith only [(le_div_iff₀ hb).mp (le_sub_iff_add_le.mp hi)]
    have hp : (0:ℝ)<J.loc i := by exact_mod_cast J.pos _
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos hb hp))
    rw [Book.mixValue,Book.mixLimit,min_eq_left hz] at he
    rw [Book.value]
    linarith only [he]

lemma optimal (hp : Prob p) (hm : (F.book d e).Position F.chart b p) (hb : 0<b) :
    D.menu.Optimal D.rows (1/b-1) (F.bar p) := by
  refine ⟨F.bar_mem hp,?_,?_⟩
  · rw [F.idx_bar,le_sub_iff_add_le,le_div_iff₀' hb,add_comm]
    exact hm.1
  intro q hq he
  obtain ⟨i,rfl⟩ := F.cover q hq
  rw [←show F.chart.idx i=Mean.idx (D.label (F.tag i)) from F.tag_idx i] at he
  have hh := single hm hb i he
  rw [Book.innerCost,cost,Book.value] at hh
  unfold Book.ax at hh
  rw [avg_add,avg_scale] at hh
  rw [Mean.objective,Mean.objective,F.height_bar d e,F.price_bar d e,F.radius_bar d e,add_sub_cancel]
  apply le_of_mul_le_mul_left _ hb
  change b*(1/b*OracleGame.Ladder.avg p (F.book d e).L + OracleGame.Ladder.avg p (F.book d e).P + _)
      ≤ b*(1/b*(F.book d e).L i+(F.book d e).P i+(F.book d e).R i^2/2)
  simp only [mul_add,←mul_assoc,mul_one_div_cancel hb.ne',one_mul]
  linear_combination hh

lemma ordinary (ht : D.ε<e) (hb : b∈Icc (0:ℝ) 1) (hp : Prob p)
    (hm : (F.book d e).Position F.chart b p) : (F.book d e).GoodAt F.chart D.S.c b p := by
  have hx : (F.book d e).barrier D.S.c b=D.target b := by
    rw [Book.barrier,Deck.target,add_comm (b^2*Y^2),add_comm (b*D.S.c*Y)]
    rfl
  rw [Book.GoodAt,hx]
  rcases hb.1.eq_or_lt with h|h
  · rw [←h,zero_mul,zero_add]
    exact D.zero_target.trans_lt (D.ep.trans ht)
  have hy : 0≤1/b-1 := sub_nonneg.mpr ((le_div_iff₀ h).mpr (by simpa using hb.2))
  have hu := D.mean _ hy _ (F.optimal hp hm h)
  change D.menu.Ok D.ε (1/b-1) (F.bar p) at hu
  have hv : b*D.menu.target (1/b-1)=D.target b := by
    rw [Mean.Menu.target,Deck.target,←Deck.objective_scale h,
      show D.menu.c=D.S.c from rfl,show D.menu.x=D.S.data.Xc from rfl]
    field_simp
    ring
  rw [Mean.Menu.Ok,add_sub_cancel,one_div_one_div,hv,Mean.Menu.gain,F.price_bar d e,F.radius_bar d e,
    F.idx_bar] at hu
  rw [show (F.book d e).α=D.menu.α from rfl]
  linarith! only [hu,ht]
end Alignment

end PL01.Family.Coin.Noise.Compute
