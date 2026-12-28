import Papers.CherryBonus
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ x y u s t : ℝ}
universe e
open Interp
variable {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {P : E} {r : Profile N} {D H Y : Mat N}

variable {i j n : ℕ} {l : Ix N}
variable {m : Mix N}
variable {b : Bonus N}

namespace Bonus.Good
variable (h : b.Good r m)
include h

lemma nonnegative (F : Smooth E) (D : Mat N) (j : Ix N) (hj : j < r.p) :
    0 ≤ b.a j*record F D j j := by
  rw [gram_record,real_inner_self_eq_norm_sq]
  exact mul_nonneg (h.diag _ hj).le (sq_nonneg _)

lemma radius (F : Smooth E) :
    ‖m.arm r F‖^2 ≤ b.rV r m*b.sum r (record F (m.plus r)) := by
  let G := vectors F (m.plus r)
  let f := fun i => if i < r.p then |m.orig r.p i|/√(b.a i) else 0
  let g := fun i => if i < r.p then √(b.a i)*‖G i‖ else 0
  have h₁ : ∑ i,f i^2=b.rV r m := by
    unfold Bonus.rV firstSum
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    split
    next hi => rw [div_pow,sq_abs,Real.sq_sqrt (h.diag i hi).le]
    norm_num
  have h₂ : ∑ i,g i^2=b.sum r (record F (m.plus r)) := by
    unfold Bonus.sum firstSum
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold g
    dsimp only
    split
    next hi =>
      rw [mul_pow,Real.sq_sqrt (h.diag i hi).le,gram_record,real_inner_self_eq_norm_sq]
    norm_num
  have h₃ : ‖m.arm r F‖ ≤ ∑ i,f i*g i := by
    unfold Mix.arm Fair.sumRow
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    unfold f g
    split
    next hi =>
      rw [norm_smul,Real.norm_eq_abs,←mul_assoc,div_mul_cancel₀ _
        (Real.sqrt_pos.mpr (h.diag i hi)).ne']
    simp
  rw [←h₁,←h₂]
  exact (pow_le_pow_left₀ (norm_nonneg _) h₃ 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
end Bonus.Good

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
