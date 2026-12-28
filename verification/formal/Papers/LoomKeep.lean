import Papers.LoomReply
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}

lemma edge_zero (B : Slot N) (V O : Mat N) (t : ℝ) :
    lift (answer B V O t) 0 0=lift (matrix B) 0 0 := by
  have e := diagonal_reply B V O t (0 : Ix N)
  simpa only [dot,Fin.val_zero,range_zero,sum_empty,add_zero] using e

lemma debit_reply (B : Slot N) (V O : Mat N) (t : ℝ) (hk : k≤N) :
    debitAt k (perturb B V t) (answer B V O t)=debitAt k (table B) (matrix B) := by
  rw [debitAt,debitAt,debit,debit,edge_zero]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  exact diagonal_reply _ _ _ _ ⟨j+1,by have := mem_range.mp hj;omega⟩

lemma triangular.last (h : triangular V) (q : Ix N) : V (Fin.last N) q=0 := by
  by_contra he
  exact (lt_irrefl N) (h _ _ he).2

lemma triangular.dummy (h : triangular V) (e : ¬q<p) : V p q=0 := by
  by_contra he
  exact e (h _ _ he).1

lemma last_diag (hv : triangular V) (ho : triangular O) (B : Slot N) (t : ℝ) :
    lift (answer B V O t) N N=lift (matrix B) N N := by
  have e : strain B V O t (Fin.last N) (Fin.last N)=0 := by
    simp [strain,firstSum,hv.last,ho.last]
  change lift _ (Fin.last N).val (Fin.last N).val=lift _ (Fin.last N).val (Fin.last N).val
  rw [lift_val,lift_val]
  simp [answer,e]

lemma same_score (hn : 0<N) (hv : triangular V) (ho : triangular O) (B : Slot N) (t : ℝ) :
    meanLoss (perturb B V t) (answer B V O t)=meanLoss (table B) (matrix B) := by
  rw [meanLoss,meanLoss,score_eq hn,score_eq hn,last_diag hv ho]
  exact congrArg (fun a => a-lift (matrix B) N N/2) (debit_reply B V O t le_rfl)

end PL01.Family.Coin.Fixed.Core.Star
