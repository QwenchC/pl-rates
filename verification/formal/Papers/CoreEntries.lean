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

def spike (i j : ℕ) : Table := fun a b =>
  if max a b=i ∧ min a b=j then 1 else 0

def Sym (M : Table) := ∀ i j, M i j=M j i

def components (N : ℕ) (f : Table → ℝ) (M : Table) :=
  ∑ i ∈ Finset.range (N+1),∑ j ∈ Finset.range (i+1),f (spike i j)*M i j

def Repr (N : ℕ) (f : Table → ℝ) : Prop := ∀ M, Sym M → f M = components N f M

lemma components_eq (N : ℕ) (f : Table → ℝ) (M : Table) :
    components N f M = lower N (fun i j => f (spike i j)) M := by
  apply sum_congr rfl
  intro i _
  rw [sum_range_succ,add_comm]

lemma Repr.entry (hi : i≤N) (hj : j≤N) : Repr N (fun M => M i j) := by
  intro M hM
  simp only [components,spike,ite_mul,one_mul,zero_mul]
  rw [sum_eq_single_of_mem (max i j) (mem_range.mpr (by omega))]
  · simp only [true_and]
    rw [sum_eq_single_of_mem (min i j) (mem_range.mpr (by omega))]
    · rw [ite_eq_left rfl]
      rcases le_total i j with h|h
      · rw [max_eq_right h,min_eq_left h,hM i j]
      rw [max_eq_left h,min_eq_right h]
    intro a _ ha
    exact ite_eq_right (Ne.symm ha)
  intro a _ ha
  apply sum_eq_zero
  intro b _
  exact ite_eq_right fun h => ha h.1.symm

namespace Repr
variable {f g : Table → ℝ}
lemma add (hf : Repr N f) (hg : Repr N g) : Repr N (fun M => f M+g M) := by
  intro M h
  dsimp only
  rw [hf M h,hg M h]
  simp only [components,add_mul,sum_add_distrib]

lemma sub (hf : Repr N f) (hg : Repr N g) : Repr N (fun M => f M-g M) := by
  intro M h
  dsimp only
  rw [hf M h,hg M h]
  simp only [components,sub_mul,sum_sub_distrib]

lemma mul (r : ℝ) (hf : Repr N f) : Repr N (fun M => r*f M) := by
  intro M h
  dsimp only
  rw [hf M h]
  simp only [components,mul_assoc,mul_sum]

lemma total {g : ℕ → Table → ℝ} (h : ∀ l < i, Repr N (g l)) :
    Repr N (fun M => ∑ l ∈ Finset.range i,g l M) := by
  induction i with
  | zero => intro M _;simp [components]
  | succ i ih =>
    simp only [sum_range_succ]
    exact (ih fun l hl => h l (by omega)).add (h _ (by omega))
end Repr

end Core

end Coin.Fixed
end PL01.Family
