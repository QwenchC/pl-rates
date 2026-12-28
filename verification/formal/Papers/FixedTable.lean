import Papers.FixedEndpoint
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

abbrev Table := ℕ → ℕ → ℝ

variable {N : ℕ} {G H M T S : ℕ → E}

def wt (N j : ℕ) := if j=0 then half else node N j
def weight (N : ℕ) := (N:ℝ)-1+2*half
def ideal (N : ℕ) : Table := fun i j => 1+2*wt N j*(tailSum N j-tailSum N i)

omit [CompleteSpace E] in
def place (A : Table) (G : ℕ → E) (i : ℕ) := ∑ j ∈ Finset.range i,A i j • G j

def site (F : Smooth E) (A : Table) (i : ℕ) : E :=
  ∑ j ∈ Finset.range i, A i j • (if _h : j < i then negGrad F (site F A j) else 0)
termination_by i

def gradients (F : Smooth E) (A : Table) := fun i => negGrad F (site F A i)
def output (F : Smooth E) (A : Table) (N : ℕ) := F.f (site F A N)
def front (N : ℕ) (G : ℕ → E) (i : ℕ) := ∑ j ∈ Finset.range i,wt N j • G j
def center (N : ℕ) (G : ℕ → E) := front N G (N+1)

lemma played (F : Smooth E) (A : Table) (i : ℕ) :
    site F A i=place A (gradients F A) i := by
  rw [site,place]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dite_eq_left (Finset.mem_range.mp hj)]
  rfl

@[simp] lemma start (F : Smooth E) (A : Table) : site F A 0=0 := by simp [played,place]

omit [CompleteSpace E]
lemma wt_bound (N i : ℕ) : wt N i ∈ Icc (1/2:ℝ) 1 := by
  unfold wt node; split_ifs <;> first | exact mid | norm_num

lemma wt_zero (N : ℕ) : wt N 0=half := by simp [wt]
lemma wt_node (N i : ℕ) : wt N (i+1)=node N (i+1) := by simp [wt]
lemma half_sq : half^2=1/2 := sq_sqrt (by norm_num)
lemma weight_bound (hn : 0<N) : 1 ≤ weight N := by
  have ht : (1:ℝ) ≤ N := by exact_mod_cast hn
  unfold weight
  linarith only [ht,mid.1]

lemma remaining (hi : i ≤ N) : ∑ j ∈ Finset.range (i+1),wt N j=half+tailSum N 0-tailSum N i := by
  induction i with
  | zero => simp [wt_zero]
  | succ i ih =>
    rw [Finset.sum_range_succ,ih (by omega),wt_node]
    linarith only [split (show i<N from hi)]

lemma sum_weights (hn : 0<N) : ∑ j ∈ Finset.range (N+1),wt N j=weight N := by
  rw [remaining le_rfl,tailSum,tailSum,ite_eq_left rfl,ite_eq_right hn.ne,Nat.cast_zero,weight]
  ring

end Coin.Fixed
end PL01.Family
