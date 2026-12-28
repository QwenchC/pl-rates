import Papers.FixedPass
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

omit [CompleteSpace E]
def reserve (n i : ℕ) := (2+(n:ℝ)-i)/16*25^i

lemma reserve_step (h : i ≤ n) :
    reserve n i+(1+(n:ℝ)-i)*25^i ≤ reserve n (i+1) := by
  have hi : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
  unfold reserve
  rw [Nat.cast_add,Nat.cast_one,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 25^i),
    show (0:ℝ) ≤ 25^i by positivity]

variable {g h j₀ : ℕ → ℝ} {G M T S H J : ℕ → E}
namespace Pass
variable (u₀ : Pass n e α b g G M T S H)
include u₀

lemma nn : 0 ≤ load (H 0) e := by
  have hh := u₀.err
  unfold load
  positivity

lemma telescope (hi : 1 ≤ i) (hn : i ≤ n) :
    ⟪α • G 1+b • M 0,H 0⟫ ≤ pot (G i) (T i) (M i) (S i)+reserve n i*load (H 0) e := by
  induction i,hi using Nat.le_induction with
  | base =>
    rw [u₀.x,u₀.y,open_cost (u₀.tail 0 u₀.len)]
    exact le_add_of_nonneg_right (mul_nonneg (by
      unfold reserve; rw [Nat.cast_one]; have : 0 ≤ (n:ℝ) := by positivity
      apply mul_nonneg _ (by positivity); linarith) u₀.nn)
  | succ i hi ih =>
    have ht : i<n := hn
    have hu : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast ht.le
    have ha := mul_le_mul_of_nonneg_left (u₀.square hi ht.le) (by
      linarith only [hu] : 0 ≤ 1+(n:ℝ)-i)
    have hd := adjustment (u₀.tail i ht) (T i) (H i) (S i) (G i)
    rw [u₀.next i hi ht,u₀.grow i hi ht]
    linarith only [ih ht.le,ha,hd,u₀.paid i hi ht,
      mul_le_mul_of_nonneg_right (reserve_step ht.le) u₀.nn]

theorem transfer : ⟪α • G 1+b • M 0,H 0⟫ ≤ 25^n*(‖H 0‖^2+9*e) := by
  have ho := u₀.telescope u₀.len le_rfl
  rw [pot,u₀.stop,inner_zero_left,add_zero,reserve,show 2+(n:ℝ)-n=2 by ring] at ho
  have hs := u₀.square u₀.len le_rfl
  unfold load at ho hs
  have ht : (0:ℝ) ≤ 25^n := by positivity
  linarith only [ho,hs,u₀.end_bound,u₀.err,
    mul_nonneg ht (sq_nonneg ‖H 0‖),mul_nonneg ht u₀.err]

end Pass

end Coin.Fixed
end PL01.Family
