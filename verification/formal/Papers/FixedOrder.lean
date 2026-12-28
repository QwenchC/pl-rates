import Papers.FixedList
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

abbrev Jobs := List (ℕ × ℕ)
def row (o s m : ℕ) : Jobs := (List.range m).map fun j => (o,s+j)
def grid1 (N : ℕ) : ℕ → Jobs
  | 0 => []
  | m+1 => grid1 N m ++ row (N-(m+1)) (N-(m+1)) (m+1)
def grid2 (N m : ℕ) := grid1 N (N-1) ++ row 0 2 m
def schedule (N : ℕ) := grid2 N (N-2)

def priorReady (J : Jobs) (o i : ℕ) :=
  o=i ∨ (o,i-1) ∈ J ∨ (o=0 ∧ i=2 ∧ (1,1) ∈ J)

inductive Ordered (N : ℕ) : Jobs → Prop
  | nil : Ordered N []
  | next {J : Jobs} {o i : ℕ} : Ordered N J → 1 ≤ i → o ≤ i → i<N →
      priorReady J o i → (mode o i=0 → ∀ j, i < j → j<N → (i+1,j) ∈ J) →
      Ordered N (J++[(o,i)])

variable {J : Jobs} {m s₀ : ℕ}

lemma row_step (o s m : ℕ) : row o s (m+1)=row o s m++[(o,s+m)] := by
  simp [row,List.range_succ]

lemma contains (lo : s ≤ i) (hi : i < s+m) (o : ℕ) : (o,i) ∈ row o s m := by
  apply List.mem_map.mpr
  exact ⟨i-s,List.mem_range.mpr (by omega),by simp [Nat.add_sub_of_le lo]⟩

lemma grid1_tail (hm : m+1 ≤ N) (hi : N-m ≤ i) (ht : i<N) :
    (N-m,i) ∈ grid1 N m := by
  cases m with
  | zero => omega
  | succ m =>
    rw [grid1,List.mem_append]
    exact Or.inr (contains hi (by omega) _)

lemma ordered_row (base : Ordered N J) (ho : 1 ≤ o)
    (hh : ∀ j, o < j → j<N → (o+1,j) ∈ J)
    (ht : o+m ≤ N) : Ordered N (J++row o o m) := by
  induction m with
  | zero => simpa [row] using base
  | succ m ih =>
    rw [row_step,←List.append_assoc]
    refine Ordered.next (ih (by omega)) (by omega) (by omega) (by omega) ?_ ?_
    · by_cases he : m=0
      · exact Or.inl (by omega)
      exact Or.inr (Or.inl (List.mem_append.mpr (Or.inr (contains (by omega) (by omega) o))))
    intro h j hj hn
    have he : m=0 := by
      by_contra hz
      simp [mode,show o≠0 by omega,hz] at h
    subst m
    exact List.mem_append.mpr (Or.inl (hh j hj hn))

lemma ordered1 (hm : m+1 ≤ N) : Ordered N (grid1 N m) := by
  induction m with
  | zero => exact Ordered.nil
  | succ m ih =>
    rw [grid1]
    refine ordered_row (ih (by omega)) (by omega) ?_ (by omega)
    intro j hj ht
    rw [show N-(m+1)+1=N-m by omega]
    exact grid1_tail (by omega) (by omega) ht

end Coin.Fixed
end PL01.Family
