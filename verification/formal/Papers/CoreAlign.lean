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

variable {x : Shape N}

def Match (N k : ℕ) (b δ : ℝ) (x : Shape N) := x=δ • costMap N k b (δ,x)
def Fits (x : Shape N) := ∀ i≤N, 0<wt N i^2-lift x i i

lemma valid (hm : Match N k b δ x) (hi : i≤N) (hj : j≤N) :
    lift x i j=δ*testCost N k b δ (damp x) (serve x) (spike i j) := by
  have he := congrFun (congrFun hm (Fin.ofNat (N+1) i)) (Fin.ofNat (N+1) j)
  simpa only [Pi.smul_apply,smul_eq_mul,costMap,Fin.val_ofNat,Nat.mod_eq_of_lt
    (Nat.lt_succ_of_le hi),Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj)] using! he

lemma align (hk : k≤N) (hm : Match N k b δ x) (hx : Fits x) (hM : Sym M) :
    score N (serve x) M-centerSq N (damp x) M=δ*testCost N k b δ (damp x) (serve x) M := by
  rw [repr_cost hk b δ (damp x) (serve x) M hM,components_eq,score,centerSq,lower,
    ←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have hs : damp x i^2=wt N i^2-lift x i i := sq_sqrt (hx i hi').le
  rw [add_sub_add_comm,mul_add]
  congr 1
  · rw [hs,valid hm hi' hi'];ring
  rw [←sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [serve,valid hm hi' ((mem_range.mp hj).le.trans hi')];ring

end Core

end Coin.Fixed
end PL01.Family
