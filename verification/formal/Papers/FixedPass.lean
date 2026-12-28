import Papers.FixedIteration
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
structure Pass (n : ℕ) (e α b : ℝ) (g : ℕ → ℝ) (G M T S H : ℕ → E) : Prop where
  len : 0<n
  err : 0 ≤ e
  weight : b ∈ Icc (0:ℝ) 4
  init : α+b*g 1 ∈ Icc (0:ℝ) 3
  x : T 1=(α+b*g 1) • H 0
  y : S 1=b • H 0
  tail : ∀ i<n, M i=g (i+1) • G (i+1)+M (i+1)
  stop : M n=0
  coeff : ∀ i<n, g (i+1) ∈ Icc (0:ℝ) 1
  next : ∀ i, 1 ≤ i → i<n → T (i+1)=T i+H i+g (i+1) • S (i+1)
  grow : ∀ i, 1 ≤ i → i<n → S (i+1)=S i+(2:ℝ) • H i
  shift : ∀ i, 1 ≤ i → i<n → ‖H i‖ ≤ ‖T i‖+√(2*e)
  paid : ∀ i, 1 ≤ i → i<n → ⟪G i-G (i+1),T i⟫-
    (1+(n:ℝ)-i)*(‖T i‖^2+7*e) ≤ ⟪G (i+1)+(2:ℝ) • M i,H i⟫
  end_bound : ⟪G n,T n⟫ ≤ ‖T n‖^2/2+e

variable {g h j₀ : ℕ → ℝ} {G M T S H J : ℕ → E}
namespace Pass
variable (u₀ : Pass n e α b g G M T S H)
include u₀

lemma advance (hi : 1 ≤ i) (hn : i ≤ n) :
    envelope (T i) (S i)+√(2*e) ≤ 5^i*(‖H 0‖+√(2*e)) := by
  induction i,hi using Nat.le_induction with
  | base =>
    rw [u₀.x,u₀.y,pow_one]
    linarith only [first_budget u₀.weight u₀.init (H 0),sqrt_nonneg (2*e)]
  | succ i hi ih =>
    have ht : i<n := hn
    rw [u₀.next i hi ht,u₀.grow i hi ht,pow_succ]
    linarith only [transport (Y:=S i) (u₀.coeff i ht) (u₀.shift i hi ht),ih ht.le]

def load (P : E) (e : ℝ) := 3/2*‖P‖^2+13*e

lemma square (hi : 1 ≤ i) (hn : i ≤ n) : ‖T i‖^2+7*e ≤ 25^i*load (H 0) e := by
  have he := u₀.advance hi hn
  unfold envelope at he
  have hx : ‖T i‖ ≤ 5^i*(‖H 0‖+√(2*e)) := by
    linarith only [he,norm_nonneg (S i),sqrt_nonneg (2*e)]
  have hz := pow_le_pow_left₀ (norm_nonneg _) hx 2
  rw [mul_pow,←pow_mul,Nat.mul_comm, pow_mul,show (5:ℝ)^2=25 by norm_num] at hz
  have hs : (‖H 0‖+√(2*e))^2 ≤ 3/2*‖H 0‖^2+6*e := by
    linarith only [sq_nonneg (‖H 0‖-2*√(2*e)),sq_sqrt (mul_nonneg
      (by norm_num : (0:ℝ)≤2) u₀.err)]
  unfold load
  linarith only [hz,mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 25^i),
    mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ)≤25) (n:=i)) u₀.err]

end Pass

end Coin.Fixed
end PL01.Family
