import Papers.CoreForm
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

lemma reg_dot (N i j : ℕ) (M : Table) :
    ContDiffAt ℝ 1 (fun x : Shape N => dot (serve x) M i j) 0 := by
  unfold dot
  exact contDiffAt_const.add (ContDiffAt.sum fun l _ => (serve_cont _ _ _).mul contDiffAt_const)

lemma reg_debit (N i : ℕ) (M : Table) :
    ContDiffAt ℝ 1 (fun x : Shape N => debit (serve x) M i) 0 :=
  contDiffAt_const.add (ContDiffAt.sum fun l _ => reg_dot N (l+1) (l+1) M)

lemma reg_mark (N i j : ℕ) (M : Table) :
    ContDiffAt ℝ 1 (fun x : Shape N => mark (serve x) M i j) 0 :=
  contDiffAt_const.add (ContDiffAt.sum fun l _ => reg_dot N (l+1) j M)

lemma reg_gap (N k : ℕ) (M : Table) :
    ContDiffAt ℝ 1 (fun x : Shape N => gaps N k (damp x) (serve x) M) 0 :=
  ContDiffAt.sum fun j _ => (damp_cont N j).mul ((((reg_debit N j M).sub (reg_debit N k M)).add
    (reg_mark N k j M)).sub (reg_mark N j j M))

lemma reg_sum (N : ℕ) : ContDiffAt ℝ 1 (fun x : Shape N => sumW N (damp x)) 0 :=
  ContDiffAt.sum fun i _ => damp_cont N i

lemma regular (N k : ℕ) (b : ℝ) : ContDiffAt ℝ 1 (costMap N k b) 0 := by
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  have hc : ContDiffAt ℝ 1 (fun q : ℝ × Shape N => q.2) 0 := by fun_prop
  have hs := (reg_sum N).comp (0 : ℝ × Shape N) hc
  have hg := (reg_gap N k (spike i j)).comp (0 : ℝ × Shape N) hc
  have hd := (reg_debit N k (spike i j)).comp (0 : ℝ × Shape N) hc
  simp only [Function.comp_def] at hs hg hd
  unfold costMap testCost
  fun_prop

end Core

end Coin.Fixed
end PL01.Family
