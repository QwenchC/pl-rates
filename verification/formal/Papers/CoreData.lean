import Papers.CoreTable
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

/-- Dot product of the j-th negative gradient with the lifted increment in row i. -/
def dot (D' M : Table) (i j : ℕ) := M j i+∑ l ∈ Finset.range i,D' i l*M j l
def debit (D' M : Table) (i : ℕ) := M 0 0/2+∑ l ∈ Finset.range i,dot D' M (l+1) (l+1)
def mark (D' M : Table) (i j : ℕ) := M j 0+∑ l ∈ Finset.range i,dot D' M (l+1) j
def residual (D' M : Table) (i j : ℕ) :=
  debit D' M j-debit D' M i+mark D' M i j-mark D' M j j
def charges (h : ℕ → ℝ) (i : ℕ) := ∑ l ∈ Finset.range i,h l
def paid (D' M : Table) (h : ℕ → ℝ) (i j : ℕ) :=
  residual D' M i j+charges h j-charges h i

lemma dot_eq (F : Smooth E) (D' : Table) (i j : ℕ) :
    dot D' (gram (grads F D')) (i+1) j =
      ⟪grads F D' j,tip F (run F D' (i+1))-tip F (run F D' i)⟫ := by
  let G := grads F D'
  rw [show tip F (run F D' (i+1))=tip F (run F D' i)+place D' G (i+1)+G (i+1)
    from congrArg (· + G (i+1)) (move F D' i)]
  simp only [add_assoc,add_sub_cancel_left,place,inner_add_right,inner_sum,real_inner_smul_right]
  exact add_comm _ _

lemma debit_eq (F : Smooth E) (D' : Table) (i : ℕ) :
    debit D' (gram (grads F D')) i+charges (loss F D') i =
      F.f 0-credit F (run F D' i) := by
  induction i with
  | zero => simp [debit,charges,gram,grads,gradients,credit,run]
  | succ i ih =>
    simp only [debit,charges,sum_range_succ,dot_eq] at ih ⊢
    have hs : loss F D' i = credit F (run F D' i)-credit F (run F D' (i+1))-
        ⟪grads F D' (i+1),tip F (run F D' (i+1))-tip F (run F D' i)⟫ := by
      rw [sub_eq_add_neg _ ⟪_,_⟫,←inner_neg_right,neg_sub]
      rfl
    linarith only [ih,hs]

lemma mark_eq (F : Smooth E) (D' : Table) (i j : ℕ) :
    mark D' (gram (grads F D')) i j=⟪grads F D' j,tip F (run F D' i)⟫ := by
  induction i with
  | zero => simp [mark,gram,tip,grads,gradients,run]
  | succ i ih =>
    simp only [mark,sum_range_succ,dot_eq,inner_sub_right] at ih ⊢
    linarith only [ih]

lemma paid_eq (F : Smooth E) (D' : Table) (i j : ℕ) :
    paid D' (gram (grads F D')) (loss F D') i j=fee F (run F D' i) (run F D' j) := by
  change _ = credit F (run F D' i)-credit F (run F D' j)+
    ⟪grads F D' j,tip F (run F D' i)-tip F (run F D' j)⟫
  rw [paid,residual,mark_eq,mark_eq,inner_sub_right]
  linarith only [debit_eq F D' i,debit_eq F D' j]

end Core

end Coin.Fixed
end PL01.Family
