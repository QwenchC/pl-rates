import Papers.FixedAxis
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

/-- o>0 specifies the single prefix ending at o, o=0 sums all the prefixes. -/
def amount (o i j : ℕ) : ℝ :=
  if o=0 then (i:ℝ)-j else if j < o then 1 else 0

def cut (N o i j : ℕ) := amount o i j*wt N j
def bundle (N o i : ℕ) (G : ℕ → E) := ∑ j ∈ Finset.range i, cut N o i j • G j
def mode (o i : ℕ) : ℝ := if o=0 ∨ o=i then 0 else 1
def visit (F : Smooth E) (N o i : ℕ) := loc F N i-bundle N o i (gp F N)
def close (F : Smooth E) (N o i : ℕ) := ‖negGrad F (visit F N o i)-gp F N i‖

lemma choice (o i : ℕ) : Mode (mode o i) := by unfold Mode mode;split <;> simp

omit [CompleteSpace E]
lemma group (ho : 1 ≤ o) (hi : o ≤ i) (N : ℕ) (G : ℕ → E) :
    bundle N o i G=front N G o := by
  have hx : o≠0 := by omega
  induction i,hi using Nat.le_induction with
  | base =>
    apply Finset.sum_congr (show Finset.range o=Finset.range o by rfl)
    intro j hj
    simp [cut,amount,hx,Finset.mem_range.mp hj]
  | succ i hi ih =>
    unfold bundle at ih ⊢
    rw [Finset.sum_range_succ]
    simpa [cut,amount,hx,show ¬i < o by omega] using ih

lemma first_chain (N : ℕ) (G : ℕ → E) :
    bundle N 0 1 G=bundle N 1 1 G := by simp [bundle,cut,amount]

lemma cumulative (N i : ℕ) (G : ℕ → E) :
    bundle N 0 (i+1) G=bundle N 0 i G+front N G (i+1) := by
  have he (j : ℕ) : cut N 0 (i+1) j=cut N 0 i j+wt N j := by
    simp [cut,amount];ring
  have hh : cut N 0 i i=0 := by simp [cut,amount]
  simp only [bundle,front,he,add_smul,Finset.sum_add_distrib,Finset.sum_range_succ,hh,zero_smul,add_zero]

lemma amount_bounds (hi : i ≤ N) (hj : j < i) (o : ℕ) :
    amount o i j ∈ Icc (0:ℝ) (N:ℝ) := by
  have hv : (j:ℝ)+1 ≤ i := by exact_mod_cast hj
  have ht : (i:ℝ) ≤ N := by exact_mod_cast hi
  unfold amount
  split_ifs <;> constructor <;> linarith only [hv,ht,Nat.cast_nonneg (α:=ℝ) j]

lemma cut_abs (hi : i ≤ N) (hj : j < i) (o : ℕ) : |cut N o i j| ≤ (N:ℝ) := by
  have ht := amount_bounds hi hj o
  rw [cut,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right ht.1 (mag N j)).trans ht.2

end Coin.Fixed
end PL01.Family
