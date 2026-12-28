import Papers.LaurelGrowth
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Finset
variable {N i j k : ℕ} {δ x y a b e t : ℝ} {p q : Ix N} {D M W : Mat N}
  {A : Jet (Ix N)} {h : ℕ → ℝ}
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E}
open Interp

lemma Modest.entry (h : Modest D) (hi : i ≤ N) (hj : j < i) :
    |lift D i j| ≤ 3 := by
  let a : Ix N := ⟨i,by omega⟩
  let b : Ix N := ⟨j,by omega⟩
  have hu : b < a := hj
  exact (congrArg abs (lift_val D a b)).trans_le (h a b hu)

lemma grad_bound (hd : 0 < δ) (h : Fixed.State F δ) (hw : Modest D) (hi : i ≤ N) :
    δ*‖grads F (lift D) i‖ ≤ radius i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero =>
      change δ*‖negGrad F (Core.run F (lift D) 0)‖ ≤ _
      rw [start_run]
      exact start_bound hd h
    | succ i =>
      change δ*‖negGrad F (Core.run F (lift D) (i+1))‖ ≤ _
      rw [Core.move]
      apply le_trans (mul_le_mul_of_nonneg_left (local_step hd h _ _) hd.le)
      rw [mul_add]
      apply le_trans _ (capacity i)
      refine add_le_add (ih i (by omega) (by omega)) ?_
      unfold place
      apply le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hd.le)
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have hl := Finset.mem_range.mp hj
      rw [norm_smul,Real.norm_eq_abs,mul_left_comm]
      exact mul_le_mul (hw.entry hi hl) (ih j hl (by omega)) (by positivity) (by norm_num)

lemma gram_bound (hd : 0 < δ) (h : Fixed.State F δ) (hw : Modest D) (i j : Ix N) :
    δ^2*|record F D i j| ≤ radius i.val*radius j.val := by
  have hg := gram_record F D
  rw [hg]
  apply (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg δ)).trans
  rw [sq,mul_mul_mul_comm]
  exact mul_le_mul (grad_bound hd h hw (Nat.le_of_lt_succ i.isLt))
    (grad_bound hd h hw (Nat.le_of_lt_succ j.isLt)) (by positivity) (radius_pos _).le

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
