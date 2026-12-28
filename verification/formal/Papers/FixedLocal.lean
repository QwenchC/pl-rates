import Papers.FixedEdit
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

variable {N : ℕ} {G H M T S : ℕ → E}

variable {o : ℕ}

def stepTo (F : Smooth E) (N o i : ℕ) (t : ℝ) (j : ℕ) := site F (table N o i t) (i+j)
def change (F : Smooth E) (N o i : ℕ) (t : ℝ) (j : ℕ) :=
  negGrad F (stepTo F N o i t j)-gp F N (i+j)

lemma start_move (F : Smooth E) (N o i : ℕ) (t : ℝ) :
    stepTo F N o i t 0=loc F N i + t • (-bundle N o i (gp F N)) := by
  rw [stepTo,loc,add_zero,played,played,place,place,bundle,smul_neg,Finset.smul_sum,
    ←sub_eq_add_neg,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  rw [before F N o t (Finset.mem_range.mp hj)]
  change table N o i t i j • gp F N j =
    ideal N i j • gp F N j-t • cut N o i j • gp F N j
  simp [table,edit,sub_smul,mul_smul]

lemma interior (hi : 1 ≤ i) (ht : i<N) : wt N i=1 := by
  simp [wt,node,show i≠0 by omega,ht.ne]

lemma tail_local (hi : i ≤ N) (_hj : i+j ≤ N) :
    tailSum N (i+j)=tailSum (N-i) j := by
  unfold tailSum
  split_ifs <;> first | rfl | omega | skip
  rw [Nat.cast_add,Nat.cast_sub hi]
  ring

lemma local_coeff (hi : 1 ≤ i) (hl : 1 ≤ l) (ht : i+l ≤ N) (hj : j < l) (o : ℕ) (t : ℝ) :
    table N o i t (i+l) (i+j)=coeff (N-i) (mode o i) l j := by
  rw [table,ideal,edit,coeff,ite_eq_right (by omega : ¬i+l < i),
    ite_eq_right (by omega : i+l ≠ i),interior (by omega) (by omega : i+j<N),
    tail_local (by omega) (by omega : i+j ≤ N),tail_local (by omega) ht,Nat.add_sub_cancel_left]
  split_ifs <;> first | omega | ring

lemma early_coeff (hl : 1 ≤ l) (hj : j < i) (N o : ℕ) (t : ℝ) :
    table N o i t (i+l) j=ideal N (i+l) j-shiftRate (N-i) (mode o i) l*wt N j := by
  simp [table,edit,show ¬i+l < i by omega,show l≠0 by omega,hj.le]

end Coin.Fixed
end PL01.Family
