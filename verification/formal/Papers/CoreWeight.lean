import Papers.CoreScore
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

namespace Core
open Finset
variable {N m : ℕ} {G H T : ℕ → E} {M D' : Table} {w h : ℕ → ℝ} {σ s v : ℝ}

def sumW (N : ℕ) (w : ℕ → ℝ) := ∑ i ∈ Finset.range (N+1),w i
def gaps (N k : ℕ) (w : ℕ → ℝ) (D' M : Table) :=
  ∑ j ∈ Finset.range (N+1),w j*residual D' M k j
def surcharges (N k : ℕ) (w h : ℕ → ℝ) :=
  ∑ j ∈ Finset.range (N+1),w j*(charges h j-charges h k)

omit [CompleteSpace E] in
lemma square (N : ℕ) (w : ℕ → ℝ) (G : ℕ → E) :
    centerSq N w (gram G)=‖∑ i ∈ Finset.range (N+1),w i • G i‖^2 := by
  unfold centerSq
  generalize N+1=n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,norm_add_sq_real,ih]
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sum_inner]
    have he : ∑ j ∈ Finset.range n,paired w n j*gram G n j=
        2*∑ j ∈ Finset.range n,⟪w j • G j,w n • G n⟫ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [paired,gram,real_inner_smul_right,real_inner_smul_left,real_inner_comm (G n) (G j)]
      ring
    rw [he,gram,real_inner_self_eq_norm_sq];ring

lemma test (N k : ℕ) (w : ℕ → ℝ) (hw : ∀ j ≤ N, 0 ≤ w j) (F : Smooth E) (D' : Table) :
    Tested F (run F D' k) (∑ j ∈ Finset.range (N+1),w j • grads F D' j) (sumW N w)
      (gaps N k w D' (gram (grads F D'))+surcharges N k w (loss F D')) := by
  intro v a ha
  rw [sumW,sum_mul,gaps,surcharges,sum_inner,←sum_add_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [real_inner_smul_left,←mul_add,←mul_add,
    show residual D' (gram (grads F D')) k j + (charges (loss F D') j-charges (loss F D') k) =
      fee F (run F D' k) (run F D' j) by rw [←paid_eq,paid];ring]
  exact mul_le_mul_of_nonneg_left (ha _) (hw j (Nat.le_of_lt_succ (mem_range.mp hj)))

end Core

end Coin.Fixed
end PL01.Family
