import Papers.RoofSharp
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

/-- Internal parameters are increments after each unit step. -/
def absolute (D' : Table) : Table
  | 0, _ => 0
  | i+1, j => if j < i then absolute D' i j+D' (i+1) j else
      if j=i then 1+D' (i+1) j else 0

omit [CompleteSpace E] in
lemma increment (D' : Table) (G : ℕ → E) (i : ℕ) :
    place (absolute D') G (i+1)=place (absolute D') G i+G i+place D' G (i+1) := by
  unfold place
  rw [sum_range_succ,sum_range_succ]
  have h : ∑ j ∈ Finset.range i,absolute D' (i+1) j • G j =
      (∑ j ∈ Finset.range i,absolute D' i j • G j)+∑ j ∈ Finset.range i,D' (i+1) j • G j := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [absolute,ite_eq_left (mem_range.mp hj),add_smul]
  rw [h,absolute,ite_eq_right (lt_irrefl i),ite_eq_left rfl,add_smul,one_smul]
  abel

def run (F : Smooth E) (D' : Table) := site F (absolute D')
def grads (F : Smooth E) (D' : Table) := gradients F (absolute D')
def loss (F : Smooth E) (D' : Table) (i : ℕ) :=
  fee F (run F D' i) (run F D' (i+1))
def gram (G : ℕ → E) : Table := fun i j => ⟪G i,G j⟫

lemma move (F : Smooth E) (D' : Table) (i : ℕ) :
    run F D' (i+1)=tip F (run F D' i)+place D' (grads F D') (i+1) := by
  unfold run tip
  rw [played F _ (i+1),increment,←played]
  rfl

lemma start_run (F : Smooth E) (D' : Table) : run F D' 0=0 := start _ _

omit [CompleteSpace E] in
lemma gram_sym (G : ℕ → E) (i j : ℕ) : gram G i j=gram G j i := real_inner_comm _ _

end Core

end Coin.Fixed
end PL01.Family
