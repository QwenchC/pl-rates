import Papers.FlintRuns
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star.Fair
open Saddle Finset
variable {N n k i j l : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b d r s t u v x y z L : ℝ}
variable {M D H P V Y : Mat N} {A : Jet (Ix N)} {B : Slot N} {p q : Ix N}
variable {K : Couple N k}
variable {K₀ : Couple N p.val} {T : Tail K₀}
universe u₁
open Interp
variable {E : Type u₁} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E} {X : E → ℝ → E} {Z : E}

structure Duo {p : Ix N} {K : Couple N p.val} (T : Tail K) (q : Ix N)
    (δ L β τ : ℝ) (F : Smooth E) (X : E → ℝ → E) (D H : Mat N) : Prop extends Play T q δ L F X where
  earlier : 0<p.val
  pos : 0<τ
  small : τ≤1
  down : 0<β
  order : β≤τ
  plus : D=side K q δ β τ
  minus : H=side K q δ β (-τ)

namespace Duo
variable (U : Duo T q δ L β τ F X D H)
include U

lemma match_row {i : Ix N} (hi : i≠p) : D i=H i := by
  funext j
  simp [U.plus,U.minus,side,row,hi]

lemma prior (hi : i<p.val) : positions F D i=positions F H i := by
  induction i using Nat.strong_induction_on with
  | h l ih =>
  cases l with
  | zero => exact (start_run F _).trans (start_run F _).symm
  | succ i =>
    let r : Ix N := ⟨i+1,hi.trans p.isLt⟩
    have hr : r.val=i+1 := rfl
    have hs : r<p := hi
    have he := U.match_row hs.ne
    change positions F D r.val=positions F H r.val
    rw [pos_next _ _ hr,pos_next _ H hr,ih i (by omega) (by omega)]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    split
    next h =>
      have h₁ : j.val≤ i := Nat.le_of_lt_succ h
      rw [he,grad_eq,grad_eq,ih j.val (by omega) (by omega)]
    rfl

lemma pair {i : Ix N} (hi : i<p) : vectors F D i=vectors F H i := by
  rw [grad_eq,grad_eq,U.prior hi]

lemma same_weight : weight F D p=weight F H p := by
  unfold weight firstSum
  refine sum_congr rfl fun j _ => ?_
  split
  next h => simp only [U.pair h]
  rfl

lemma support_past (h : p.val=i+1) :
    positions F H p.val=tip F (positions F D i)+
      ((1-τ) • arm K₀ δ F D+β • drift K₀ δ q F D) := by
  rw [pos_next F H h,← U.prior (show i<p.val by omega)]
  congr 1
  unfold arm drift sumRow
  rw [Finset.smul_sum,Finset.smul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split
  next he =>
    rw [←U.pair he]
    have h₁ : H p j=K₀.scheme δ p j+(β*tweak K₀ p q δ p j+ -τ*K₀.scheme δ p j) := by
      simp [U.minus,side,row]
    rw [h₁]
    module
  simp

lemma positions_diff :
    positions F D p.val-positions F H p.val=(2*τ) • arm K₀ δ F D := by
  obtain ⟨i,h⟩ := Nat.exists_eq_succ_of_ne_zero U.earlier.ne'
  rw [pos_next F D h,pos_next F H h,U.prior (show i<p.val by omega),add_sub_add_left_eq_sub]
  unfold arm sumRow
  rw [←sum_sub_distrib,Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  split
  next he =>
    rw [←U.pair he,←sub_smul]
    have h₁ : D p j-H p j=2*τ*K₀.scheme δ p j := by
      simp [U.plus,U.minus,side,row];ring
    rw [h₁,smul_smul]
  simp

lemma loss_pos : 0≤joint K₀ δ F D H := add_nonneg (U.toPlay.nonneg _) (U.toPlay.nonneg _)

end Duo

end PL01.Family.Coin.Fixed.Core.Star.Fair
