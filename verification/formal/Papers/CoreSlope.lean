import Papers.CoreFamily
import Papers.CoreOpt
import Papers.CoreDistance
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

variable {x : Shape N}

def slope (N k : ℕ) (b δ : ℝ) (x : Shape N) :=
  ∑ i ∈ Finset.range (N+1),
    testCost N k b δ (damp x) (serve x) (spike i i)/(wt N i+damp x i)

lemma slope_eq (hn : 0<N) (hm : Match N k b δ x) (hf : Fits x) :
    weight N - sumW N (damp x)=δ*slope N k b δ x := by
  rw [←sum_weights hn,sumW,slope,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  have hs : damp x i^2=wt N i^2-lift x i i := sq_sqrt (hf i h).le
  have hn' : 0<wt N i+damp x i := add_pos_of_pos_of_nonneg (weight_pos N i) (sqrt_nonneg _)
  rw [←mul_div_assoc,eq_div_iff hn'.ne']
  linarith only [hs,valid hm h h]

def price (N k : ℕ) (b δ : ℝ) (x : Shape N) :=
  2*(weight N+sumW N (damp x))*slope N k b δ x+2*sumW N (damp x)^2*b

lemma price_eq (hn : 0<N) (hm : Match N k b δ x) (hf : Fits x) :
    target x b δ=2*weight N^2-δ*price N k b δ x := by
  unfold target price
  linear_combination -2*(weight N+sumW N (damp x))*slope_eq hn hm hf

lemma ref_sym (N : ℕ) : Sym (ref N) := by
  intro i j
  by_cases h : i=j
  · rw [h]
  simp [ref,h,Ne.symm h]

end Core

end Coin.Fixed
end PL01.Family
