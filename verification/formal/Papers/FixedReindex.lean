import Papers.FixedLocal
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

variable {s : ℕ}

omit [CompleteSpace E] in
lemma base_shift (hl : 1 ≤ l) (N i o : ℕ) (t : ℝ) (G : ℕ → E) :
    place (table N o i t) G (i+l) =
      place (ideal N) G (i+l)-shiftRate (N-i) (mode o i) l • front N G (i+1) := by
  let β := shiftRate (N-i) (mode o i) l
  have he (j : ℕ) : edit N o i t (i+l) j=if j ≤ i then β*wt N j else 0 := by
    rw [edit,ite_eq_right (by omega : ¬i+l < i),ite_eq_right (by omega : i+l≠i),
      Nat.add_sub_cancel_left]
  have ht : ∑ j ∈ Finset.range (i+l),edit N o i t (i+l) j • G j=β • front N G (i+1) := by
    conv_lhs =>
      enter [1]
      rw [show i+l=i+1+(l-1) by omega]
    rw [Finset.sum_range_add,front,Finset.smul_sum]
    have hz : ∑ j ∈ Finset.range (l-1),edit N o i t (i+l) (i+1+j) • G (i+1+j)=0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [he,ite_eq_right (by omega : ¬i+1+j ≤ i),zero_smul]
    rw [hz,add_zero]
    apply Finset.sum_congr rfl
    intro j hj
    rw [he,ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),mul_smul]
  simp only [place,table,sub_smul,Finset.sum_sub_distrib,ht,β]

lemma actual_shift (F : Smooth E) (hi : 1 ≤ i) (hl : 1 ≤ l) (ht : i+l ≤ N)
    (o : ℕ) (t : ℝ) :
    stepTo F N o i t l=loc F N (i+l)-
      shiftRate (N-i) (mode o i) l • partialSum F N (i+1)+
      offset (N-i) (mode o i) (change F N o i t) l := by
  let A := table N o i t
  have he : place A (fun j => gradients F A j-gp F N j) (i+l)=
      offset (N-i) (mode o i) (change F N o i t) l := by
    rw [place,Finset.sum_range_add]
    have hz : ∑ j ∈ Finset.range i,A (i+l) j • (gradients F A j-gp F N j)=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [show gradients F A j=gp F N j from before F N o t (Finset.mem_range.mp hj),
        sub_self,smul_zero]
    rw [hz,zero_add]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [A]
    rw [local_coeff hi hl ht (Finset.mem_range.mp hj)]
    rfl
  rw [stepTo,played,loc,played,←he,←sub_place]
  have hb := base_shift hl N i o t (gp F N)
  change place A _ (i+l)=place (ideal N) (gp F N) (i+l)-_+_
  unfold partialSum
  rw [←hb]
  dsimp only [A]
  abel

end Coin.Fixed
end PL01.Family
