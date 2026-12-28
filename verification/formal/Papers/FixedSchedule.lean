import Papers.FixedOrder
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
variable {d : ℝ}

variable {J : Jobs} {m : ℕ}

lemma grid1_all (hm : m+1 ≤ N) (ho : N-m ≤ o) (hi : o ≤ i) (ht : i<N) :
    (o,i) ∈ grid1 N m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : N-(m+1)=o
    · subst o
      exact grid1_tail hm hi ht
    rw [grid1,List.mem_append]
    exact Or.inl (ih (by omega) (by omega))

lemma primary (hn : 2 ≤ N) (ho : 1 ≤ o) (hi : o ≤ i) (ht : i<N) :
    (o,i) ∈ grid1 N (N-1) :=
  grid1_all (by omega) (by omega) hi ht

lemma ordered2 (hn : 2 ≤ N) (hh : 2+m ≤ N) : Ordered N (grid2 N m) := by
  induction m with
  | zero => simpa [grid2,row] using ordered1 (show N-1+1 ≤ N by omega)
  | succ m ih =>
    rw [grid2,row_step,←List.append_assoc]
    refine Ordered.next (ih (by omega)) (by omega) (by omega) (by omega) ?_ ?_
    · by_cases hz : m=0
      · exact Or.inr (Or.inr ⟨rfl,by omega,List.mem_append.mpr
          (Or.inl (primary hn le_rfl le_rfl (by omega)))⟩)
      exact Or.inr (Or.inl (List.mem_append.mpr (Or.inr (contains (by omega) (by omega) _))))
    intro _ j hj ht
    exact List.mem_append.mpr (Or.inl (primary hn (by omega) (by omega) ht))

theorem ordered (hn : 2 ≤ N) : Ordered N (schedule N) := ordered2 hn (by omega)

lemma finished (hn : 2 ≤ N) : (0,N-1) ∈ schedule N ∨
    N-1=1 ∧ (1,1) ∈ schedule N := by
  by_cases h : N=2
  · exact Or.inr ⟨by omega,List.mem_append.mpr (Or.inl (primary hn le_rfl le_rfl (by omega)))⟩
  exact Or.inl (List.mem_append.mpr (Or.inr (contains (by omega) (by omega) _)))

lemma grid1_size (N m : ℕ) : 2*(grid1 N m).length=m*(m+1) := by
  induction m with
  | zero => simp [grid1]
  | succ m ih =>
    rw [grid1,List.length_append,Nat.mul_add,ih]
    simp only [row,List.length_map,List.length_range]
    ring

def copies (N : ℕ) := N*(N-1)/2+N-2

lemma number (hn : 2 ≤ N) : (schedule N).length = copies N := by
  have he := grid1_size N (N-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N),Nat.mul_comm (N-1)] at he
  simp only [schedule,grid2,List.length_append,row,List.length_map,List.length_range,copies]
  omega

end Coin.Fixed
end PL01.Family
