import Papers.FixedLate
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
def early (F : Smooth E) (N o i : ℕ) :=
  if o=i then 0 else bundle N o (i-1) (gp F N)
def prior (F : Smooth E) (N o i : ℕ) := loc F N (i-1)-early F N o i
def near (F : Smooth E) (N o i : ℕ) (d : ℝ) :=
  ‖negGrad F (prior F N o i)-gp F N (i-1)‖ ≤ d

lemma prior_close (he : o≠i) (h : close F N o (i-1) ≤ d) : near F N o i d := by
  rw [near,prior,early,ite_eq_right he]
  exact h
lemma prior_same (hd : 0 ≤ d) (F : Smooth E) (N i : ℕ) : near F N i i d := by
  rw [near,prior,early,ite_eq_left rfl,sub_zero,show negGrad F (loc F N (i-1))=gp F N (i-1)
    by rfl,sub_self,norm_zero]
  exact hd

lemma target_eq (hi : 1 ≤ i) (ho : o ≤ i) (ht : i<N) (F : Smooth E) :
    goal (loc F N i) (-bundle N o i (gp F N)) (partialSum F N i)
        (mode o i) (factor (N-i) (mode o i)) =
      tip F (loc F N (i-1))-early F N o i := by
  have hn : 0<N-i := by omega
  have hpos : 0 < factor (N-i) 0 := by
    have hu := factor_bounds (show Mode 0 from Or.inl rfl) hn
    linarith only [hu.1]
  rw [goal,position F hi ht]
  by_cases hz : o=0
  · subst o
    have h : mode 0 i=0 := by simp [mode]
    have he := cumulative N (i-1) (gp F N)
    rw [Nat.sub_add_cancel hi] at he
    rw [h,sub_zero,div_self hpos.ne',one_smul,he,early,ite_eq_right (show 0≠i by omega),
      partialSum]
    module
  by_cases he : o=i
  · subst o
    rw [show mode i i=0 by simp [mode],sub_zero,div_self hpos.ne',one_smul,early,
      ite_eq_left rfl,group hi le_rfl,partialSum]
    module
  have hh : mode o i=1 := by simp [mode,hz,he]
  have hf : factor (N-i) 1=2 := by simp [factor]
  rw [hh,hf,show (2:ℝ)/(2-1)=2 by norm_num,early,ite_eq_right he,
    group (by omega : 1 ≤ o) ho,group (by omega : 1 ≤ o) (by omega : o ≤ i-1)]
  abel

lemma gap_prior (F : Smooth E) (N o i : ℕ) :
    tip F (prior F N o i)-(tip F (loc F N (i-1))-early F N o i) =
      negGrad F (prior F N o i)-gp F N (i-1) := by
  rw [tip,tip,show negGrad F (loc F N (i-1))=gp F N (i-1) from rfl,prior]
  abel

end Coin.Fixed
end PL01.Family
