import Papers.TwinBalance
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

def weightedGap (k : ℕ) (D M : Mat N) := dotV (weightsAt M) (gap k D M)

lemma test_weight (hm : symm M) (hr : Saddle.regular M Finset.univ) (j : Ix N) :
    ∑ i,weightsAt M i*M i j=1 := by
  rw [←hr.active (mem_univ j),act]
  exact sum_congr rfl fun i _ => by rw [hm i j,mul_comm];rfl

lemma charge_one (hm : symm M) (hr : Saddle.regular M Finset.univ) (p : Ix N) (D : Mat N) :
    (∑ i : Ix N, weightsAt M i*dot (lift D) (lift M) p.val i.val)=1+tally D p := by
  simp only [dot_fin,mul_add,sum_add_distrib,test_weight hm hr]
  congr 1
  simp only [firstSum,mul_sum]
  rw [sum_comm,tally,firstSum]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j<p
  · simp only [ite_eq_left hj]
    calc
      _=D p j*∑ i,weightsAt M i*M i j := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ = D p j := by rw [test_weight hm hr,mul_one]
  simp [hj]

lemma difference_eq (h : p.val=i+1) (hm : symm M) (hr : Saddle.regular M Finset.univ)
    (D : Mat N) :
    weightedGap p.val D M-weightedGap i D M=difference p M D := by
  rw [weightedGap,weightedGap,dotV,dotV,difference,←charge_one hm hr p D]
  change _ = _ - (∑ i,weightsAt M i)*rowCost p D M
  rw [sum_mul,←sum_sub_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [gap,gap,rowCost,h,delta_res]
  ring

lemma seed_pay (hk : k<N) : weightedGap k (base N) (seed N)=Core.width N k := by
  have hn : 0<N := by omega
  rw [weightedGap,weights_seed hn]
  exact dot_origin hn hk

lemma center_cost (K : Couple N p.val) (h : p.val=i+1) (δ : ℝ) :
    debitAt p.val (table (K.block δ)) (matrix (K.block δ))-
      debitAt i (table (K.block δ)) (matrix (K.block δ)) =
        rowCost p (K.scheme δ) (K.mat δ) := by
  simp only [debitAt,rowCost,Couple.scheme,Couple.mat,h,debit,sum_range_succ]
  ring

end PL01.Family.Coin.Fixed.Core.Star
