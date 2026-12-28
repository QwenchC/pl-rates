import Papers.FixedTable
import Papers.BatchLower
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

open Ill Batch
def strategy (A : Table) : Alg E := fun L =>
  place A (fun j => -(L.getD j (0,0)).2) L.length

lemma length_play (F : Smooth E) (M : Alg E) (i : ℕ) : (play F M i).length=i := by
  induction i <;> simp [play, *]

lemma read_play (F : Smooth E) (M : Alg E) (hj : j < i) :
    (play F M i)[j]?=some (response F (query F M j)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [play]
    by_cases he : j=i
    · subst j
      rw [List.getElem?_append_right (by rw [length_play]),length_play,Nat.sub_self]
      rfl
    rw [List.getElem?_append_left (by rw [length_play];omega)]
    exact ih (by omega)

theorem execution (F : Smooth E) (A : Table) (i : ℕ) : query F (strategy A) i=site F A i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [played,query]
    change place A (fun j => -((play F (strategy A) i).getD j (0,0)).2)
      (play F (strategy A) i).length=_
    rw [length_play,place,place]
    apply Finset.sum_congr rfl
    intro j hj
    have hh := Finset.mem_range.mp hj
    rw [List.getD_eq_getElem?_getD,read_play F _ hh,ih j hh]
    rfl

lemma inside (A : Table) : Spans (strategy (E:=E) A) := by
  constructor
  · simp [strategy,place]
  intro F n W h
  rw [execution,played,place]
  apply Submodule.sum_mem
  intro j hj
  have hh := h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  rw [execution] at hh
  exact W.smul_mem _ (W.neg_mem hh)

end Coin.Fixed
end PL01.Family
