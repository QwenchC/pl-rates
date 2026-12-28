import Papers.CoreData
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

def score (N : ℕ) (D' M : Table) := ∑ i ∈ Finset.range (N+1),
  ((wt N i)^2*M i i+∑ j ∈ Finset.range i,D' i j*M i j)

def lower (N : ℕ) (A M : Table) := ∑ i ∈ Finset.range (N+1),
  (A i i*M i i+∑ j ∈ Finset.range i,A i j*M i j)

def paired (w : ℕ → ℝ) : Table := fun i j => 2*w i*w j
def centerSq (N : ℕ) (w : ℕ → ℝ) (M : Table) :=
  ∑ i ∈ Finset.range (N+1),(w i^2*M i i+∑ j ∈ Finset.range i,paired w i j*M i j)

lemma score_eq (hn : 0<N) (D' M : Table) : score N D' M = debit D' M N-M N N/2 := by
  let f i := wt N i^2*M i i+∑ j ∈ Finset.range i,D' i j*M i j
  change ∑ i ∈ Finset.range (N+1),f i=_
  rw [sum_range_succ',debit]
  have h0 : f 0=M 0 0/2 := by simp [f,wt_zero,half_sq];ring
  have h i (_hi : i<N) : f (i+1)=dot D' M (i+1) (i+1)-(if i+1=N then M N N/2 else 0) := by
    unfold f dot
    rw [wt_node,node]
    split
    · rename_i he;rw [half_sq,he];ring
    ring
  have hf : ∑ i ∈ Finset.range N,f (i+1) =
      ∑ i ∈ Finset.range N,(dot D' M (i+1) (i+1)-(if i+1=N then M N N/2 else 0)) :=
    sum_congr rfl fun i hi => h i (mem_range.mp hi)
  have ht : ∑ i ∈ Finset.range N,(if i+1=N then M N N/2 else 0)=M N N/2 := by
    rw [sum_eq_single_of_mem (N-1) (mem_range.mpr (by omega))]
    · rw [ite_eq_left (by omega)]
    intro i _ hi
    exact ite_eq_right (by omega)
  rw [h0,hf,sum_sub_distrib,ht];ring

lemma gain (hn : 0<N) (F : Smooth E) (D' : Table) :
    F.f 0-output F (absolute D') N=score N D' (gram (grads F D'))+charges (loss F D') N := by
  rw [score_eq hn]
  have h := debit_eq F D' N
  change _ = F.f 0-(output F (absolute D') N-gram (grads F D') N N/2) at h
  linarith only [h]

end Core

end Coin.Fixed
end PL01.Family
