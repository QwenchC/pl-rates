import Papers.FixedSchedule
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

def exponent (N : ℕ) (J : Jobs) := (J.map fun a => power (N-a.2)).prod
def once (m : ℕ) := ∏ j ∈ Finset.range m, power (j+1)
def triangle (m : ℕ) := ∏ j ∈ Finset.range m, power (j+1)^(m-j)
def chi (N : ℕ) := triangle (N-1)*once (N-2)
variable {m s : ℕ}

lemma exp_add (N : ℕ) (J K : Jobs) :
    exponent N (J++K)=exponent N J*exponent N K := by simp [exponent]

lemma row_exps (N o s m : ℕ) :
    exponent N (row o s m)=∏ j ∈ Finset.range m, power (N-(s+j)) := by
  induction m with
  | zero => simp [exponent,row]
  | succ m ih => rw [row_step,exp_add,ih,Finset.prod_range_succ];simp [exponent]

lemma row_prod (hs : s+m=N) (o : ℕ) : exponent N (row o s m)=once m := by
  rw [row_exps,once,←Finset.prod_range_reflect (fun j => power (j+1))]
  apply Finset.prod_congr rfl
  intro j hj
  have hh := Finset.mem_range.mp hj
  congr 1
  omega

lemma increase (m : ℕ) : triangle (m+1)=triangle m*once (m+1) := by
  rw [triangle,triangle,once,Finset.prod_range_succ,Finset.prod_range_succ (fun j => power (j+1))]
  rw [←mul_assoc,←Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    rw [show m+1-j=m-j+1 by omega,pow_succ]
  simp

lemma mass_grid (hm : m+1 ≤ N) :
    exponent N (grid1 N m)=triangle m := by
  induction m with
  | zero => simp [exponent,grid1,triangle]
  | succ m ih =>
    rw [grid1,exp_add,ih (by omega),row_prod (by omega : N-(m+1)+(m+1)=N),increase]

theorem total (hn : 2 ≤ N) : exponent N (schedule N)=chi N := by
  rw [schedule,grid2,exp_add,mass_grid (by omega),row_prod (by omega : 2+(N-2)=N)]
  rfl

lemma exp_pos (N : ℕ) (J : Jobs) : 0<exponent N J ∧ exponent N J ≤ 1 := by
  induction J with
  | nil => simp [exponent]
  | cons a J ih =>
    rw [show exponent N (a::J)=power (N-a.2)*exponent N J by simp [exponent]]
    have hp := power_range (N-a.2)
    exact ⟨mul_pos hp.1 ih.1,(mul_le_of_le_one_left ih.1.le (by linarith only [hp.2])).trans ih.2⟩

end Coin.Fixed
end PL01.Family
