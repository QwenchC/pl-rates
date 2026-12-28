import Papers.TwinDirection
import Papers.TwinMargin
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

lemma action (j : Ix N) :
    act (exchange p) (coeff N) j=1-(if j=p then weight N else 0) := by
  have hn := (coeff_pos j).ne'
  rcases lt_trichotomy j p with h|e|h
  · rw [act]
    simp only [exchange_early h,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
      Finset.mem_univ,ite_true,ite_eq_right h.ne,D₀.top]
    field_simp
    ring
  · subst j
    have hc : ∑ l∈Finset.univ.erase p,exchange p p l*coeff N l=2*widthL p := by
      rw [widthL,firstSum,mul_sum,←sum_erase_add _ _ (mem_univ p)]
      simp only [lt_self_iff_false,ite_false,mul_zero,add_zero]
      apply sum_congr rfl
      intro l hl
      rcases lt_or_gt_of_ne (mem_erase.mp hl).1 with h|h
      · rw [exchange_row h,ite_eq_left h]
      rw [exchange_symm p p l,exchange_late h,ite_eq_right h.ne',ite_eq_right (not_lt_of_ge h.le),zero_mul,mul_zero]
    rw [act,←add_sum_erase _ _ (mem_univ p),hc,exchange_mid,D₀.top,ite_eq_left rfl]
    linarith only [D₀.count]
  rw [act]
  simp [exchange_late h,h.ne',ite_mul,hn]

lemma action_share (j : Ix N) :
    act (exchange p) (share N) j=(1-(if j=p then weight N else 0))/(2*weight N) := by
  rw [act_share,D₀.action]

lemma share_mid : share N p=1/(2*weight N) := by rw [share,D₀.top]
lemma sum_action (V : Row N) :
    form (exchange p) V (share N)=(Saddle.total V-weight N*V p)/(2*weight N) := by
  rw [form,Saddle.total]
  simp only [D₀.action_share,←mul_div_assoc,←Finset.sum_div,mul_sub,mul_one,
    mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq',Finset.mem_univ,ite_true]
  ring

lemma tangent : drift (exchange p)=0 := by
  have hn : 0<N := by have := D₀.len;omega
  have hw := wt_pos hn
  rw [drift,D₀.sum_action,total_share hn,D₀.share_mid]
  field_simp
  ring

lemma pairing {V : Row N} (h : V p=0) :
    dotV (revise (exchange p)) V= -dotV (share N) V/(2*weight N) := by
  rw [dotV,dotV,←sum_neg_distrib,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [revise,D₀.action_share]
  by_cases he : j=p
  · simp [he,h]
  rw [ite_eq_right he]
  ring
end EvenPair

end PL01.Family.Coin.Fixed.Core.Star
