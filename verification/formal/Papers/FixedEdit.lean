import Papers.FixedDirection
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

def edit (N o i : ℕ) (t : ℝ) (l j : ℕ) :=
  if l < i then 0 else
  if l=i then t*cut N o i j else
  if j ≤ i then shiftRate (N-i) (mode o i) (l-i)*wt N j else 0

def table (N o i : ℕ) (t : ℝ) : Table :=
  fun l j => ideal N l j-edit N o i t l j

lemma late_rate (hi : i < l) (hl : l ≤ N) (o : ℕ) :
    shiftRate (N-i) (mode o i) (l-i) ∈ Icc (0:ℝ) 1 := by
  by_cases he : l=N
  · simp [he,shiftRate,tailSum]
  have h := less (n:=N-i) (i:=l-i) (choice o i) (by omega) (by omega)
  exact ⟨h.1,h.2.le⟩

lemma edit_bound (hl : l ≤ N) (hj : j < l) (ht : t ∈ Icc (0:ℝ) 1) (o i : ℕ) :
    |edit N o i t l j| ≤ (N:ℝ)+1 := by
  have hn : 0 ≤ (N:ℝ) := by positivity
  unfold edit
  split
  · rw [abs_zero];linarith
  split
  · rename_i he
    subst l
    rw [abs_mul,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans
      ((cut_abs hl hj o).trans (by linarith))
  split
  · have hr := late_rate (show i < l by omega) hl o
    rw [abs_mul,abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans ((mag N j).trans (by linarith))
  rw [abs_zero]
  linarith

lemma narrow_table (ht : t ∈ Icc (0:ℝ) 1) (N o i : ℕ) : Narrow N (table N o i t) := by
  intro l hl j hj
  rw [table]
  refine (abs_sub _ _).trans ?_
  unfold width
  linarith only [edit_bound hl hj ht o i,ref_coeff hl (hj.le.trans hl),Nat.cast_nonneg (α:=ℝ) N]

lemma unchanged (F : Smooth E) {A B : Table} (hi : ∀ l ≤ i, ∀ j < l,A l j=B l j) :
    site F A i=site F B i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [played,played]
    apply Finset.sum_congr rfl
    intro j hj
    have hu := Finset.mem_range.mp hj
    rw [hi i le_rfl j hu]
    simp only [gradients,ih j hu (fun l hl => hi l (hl.trans hu.le))]

lemma before (F : Smooth E) (N o : ℕ) (t : ℝ) (hj : j < i) :
    gradients F (table N o i t) j=gp F N j := by
  unfold gp gradients
  rw [unchanged F (A:=table N o i t) (B:=ideal N) (by
    intro l hl a _
    simp [table,edit,show l < i by omega])]

end Coin.Fixed
end PL01.Family
