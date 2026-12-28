import Papers.TwinLeft
import Papers.TwinRight
import Papers.TwinProject
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}
variable {R : Couple N p.val} {S : Device N i}

namespace EvenPair
variable (D₀ : EvenPair p i)
include D₀

lemma exchange_cancel (q : Ix N) :
    gap p.val (base N) (exchange p) q.rev= -gap p.val (base N) (exchange p) q := by
  have h := D₀.width
  rcases lt_trichotomy q p with e|e|e
  · have hr : p<q.rev := by
      change p.val<q.rev.val
      rw [Fin.val_rev]
      have he : q.val<p.val := e
      omega
    rw [right_gap hr,D₀.left_gap e,neg_neg]
    have ht := D₀.reverse_off q.rev
    rw [Fin.rev_rev] at ht
    rw [ht]
  · subst q
    have hr : p.rev=p := by ext;rw [Fin.val_rev];omega
    simp [hr,gap,residual]
  have hr : q.rev<p := by
    change q.rev.val<p.val
    rw [Fin.val_rev]
    have he : p.val<q.val := e
    omega
  rw [D₀.left_gap hr,right_gap e,D₀.reverse_off]

lemma exchange_zero : dotV (share N) (gap p.val (base N) (exchange p))=0 := by
  let f := fun q : Ix N => share N q*gap p.val (base N) (exchange p) q
  have he : ∑ j,f j = -∑ j,f j := by
    conv_lhs => rw [←Equiv.sum_comp Fin.revPerm f]
    rw [←sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    change share N j.rev*gap p.val (base N) (exchange p) j.rev=_
    rw [reverse_share,D₀.exchange_cancel,mul_neg]
  change ∑ j,f j=0
  linarith only [he]

lemma weight_cancel :
    dotV (revise (exchange p)) (origin N p.val) = -Core.width N p.val/(2*weight N) := by
  rw [D₀.pairing (by simp [origin,gap,residual]),dot_origin (by have := D₀.len;omega) D₀.inside]

end EvenPair

lemma score_fin (D M : Mat N) :
    meanLoss D M=∑ j : Ix N,(coeff N j^2*M j j+firstSum j (fun l => D j l*M j l)) := by
  rw [meanLoss,Core.score,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [←firstSum_eq j (fun l => lift D j.val l*lift M j.val l)]
  simp only [coeff,lift_val]

lemma diag_exchange (D₀ : EvenPair p i) (j : Ix N) :
    coeff N j^2*exchange p j j=
      (if j=p then -4*widthL p-1 else 0)+coeff N j-
       2*(if j<p then coeff N j else 0) := by
  have := coeff_pos j
  rcases lt_trichotomy j p with h|h|h
  · rw [exchange_early h,ite_eq_left rfl,ite_eq_right h.ne,ite_eq_right h.ne,ite_eq_left h]
    field_simp
    ring
  · subst j
    simp [D₀.top]
  rw [exchange_late h,ite_eq_left rfl,ite_eq_right h.ne',ite_eq_right (not_lt_of_ge h.le)]
  field_simp
  ring

lemma off_exchange (D : Mat N) (j : Ix N) (p : Ix N) :
    firstSum j (fun l => D j l*exchange p j l)=if j=p then 2*tally D p else 0 := by
  by_cases he : j=p
  · subst j
    rw [ite_eq_left rfl,firstSum,tally,firstSum,mul_sum]
    refine sum_congr rfl fun l _ => ?_
    split
    next h => rw [exchange_row h,mul_comm]
    rw [mul_zero]
  rw [ite_eq_right he,firstSum]
  apply sum_eq_zero
  intro l _
  split
  next e =>
    have h : ¬ (l=p ∧ j<p) := by rintro ⟨rfl,h⟩;exact e.not_gt h
    simp [exchange,e.ne',he,h]
  rfl

lemma EvenPair.score (D₀ : EvenPair p i) (D : Mat N) :
    meanLoss D (exchange p)=2*(tally D p-2*widthL p) := by
  have hn : 0<N := by have := D₀.len;omega
  rw [score_fin]
  simp only [diag_exchange D₀,off_exchange,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq',Finset.mem_univ,ite_true,←mul_sum]
  rw [show ∑ j,coeff N j=weight N from total_coeff hn,←D₀.count]
  unfold widthL firstSum
  ring

end PL01.Family.Coin.Fixed.Core.Star
