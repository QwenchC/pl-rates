import Papers.CragMeanPrice
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Ladder
open Mean
variable {i j v w : ℚ} {n m : ℕ} {x y z t r u b c d ε δ γ η μ ν : ℝ} {A : Plan} {p q : Label}

open Finset
namespace Deck
variable {D : Deck} {ρ : D.Id → ℝ}

lemma center_price (hb : 0<D.b₀ ρ) :
    1/(1+D.meanIdx ρ)*D.menu.gain (D.center ρ)=D.threshold ρ := by
  rw [Menu.gain,D.price_center,D.rad_center,D.idx_center,meanIdx,add_sub_cancel,
    one_div_one_div,threshold,D.avg_paid]
  have ha : D.menu.α=D.S.data.α := rfl
  rw [ha]
  field_simp
  ring

lemma objective_scale {b : ℝ} (hb : 0<b) (Y X : ℝ) :
    b*√(Y^2+(1/b-1)^2*X^2)=√((1-b)^2*X^2+b^2*Y^2) := by
  have hl := mul_nonneg hb.le (sqrt_nonneg (Y^2+(1/b-1)^2*X^2))
  apply (sq_eq_sq₀ hl (sqrt_nonneg _)).mp
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  field_simp
  ring

lemma target_avg (hb : 0<D.b₀ ρ) :
    1/(1+D.meanIdx ρ)*D.menu.target (D.meanIdx ρ)=D.target (D.b₀ ρ) := by
  rw [meanIdx,add_sub_cancel,one_div_one_div,Menu.target,target]
  rw [show D.menu.c=D.S.c from rfl,show D.menu.x=D.S.data.Xc from rfl,
    ←objective_scale hb]
  field_simp
  ring

lemma Ordinary.success (h : Ordinary ρ x) (hb : 0<D.b₀ ρ) : D.worked ρ := by
  have he := D.mean _ (mean_nonneg h.prob hb) _ (h.optimal hb)
  change D.menu.Ok D.ε (D.meanIdx ρ) (D.center ρ) at he
  rw [Menu.Ok,center_price hb,target_avg hb] at he
  exact he

lemma zero_target (D : Deck) : D.target 0≤0 := by
  have hx := D.prepared.x
  change D.S.data.Xc≤D.S.c at hx
  simp only [target,sub_zero,zero_mul,one_pow,one_mul,zero_pow (by decide : 2≠0),add_zero,sqrt_sq xp.le]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos ap xp).le (sub_nonpos.mpr
    (mul_le_mul_of_nonneg_right hx xp.le))
lemma one_target (D : Deck) : D.target 1=0 := by simp [target,sqrt_sq yp.le]
end Deck

end PL01.Family.Coin.Noise.OracleGame.Ladder
