import Papers.LoomAxial
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}
variable {O V D M Q P : Mat N} {p q : Ix N} {B : Slot N}
variable {A : Jet (Ix N)}
variable {Z : Mat N}

lemma act_share (M : Mat N) (p : Ix N) :
    act M (share N) p=act M (coeff N) p/(2*weight N) := by
  simp only [act,share,Finset.sum_div,mul_div_assoc]

lemma price_axis (hn : 0<N) (hc : coeff N p=1) (Z : Mat N) :
    4*weight N^2*curve (basic (wind p 0 Z))=
      slopeK p^2/(2*weight N)*(units Z p+tally Z p^2) := by
  have h := wt_pos hn
  rw [curve,mul_sum,units,firstSum,mul_add,mul_sum]
  rw [←sum_erase_add _ _ (mem_univ p)]
  conv_rhs =>
    lhs
    rw [←sum_erase_add _ _ (mem_univ p)]
  simp only [lt_self_iff_false,ite_false,mul_zero,add_zero]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    have e := (mem_erase.mp hi).1
    rw [act_share,side_act e hc,share]
    by_cases he : i<p
    · rw [ite_eq_left he,ite_eq_left he]
      have := coeff_pos i
      field_simp
      ring
    rw [ite_eq_right he,ite_eq_right he]
    ring
  rw [act_share,axis_act hc,share,hc]
  field_simp
  ring

lemma price_le (hn : 0<N) (hp : 0<p.val) (hc : coeff N p=1) (Z : Mat N) :
    4*weight N^2*curve (basic (wind p 0 Z))≤ slopeK p/2*units Z p := by
  rw [price_axis hn hc]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right (cauchy hp Z) (units Z p))
    (div_nonneg (sq_nonneg _) (mul_pos (by norm_num) (wt_pos hn)).le))
  have hh := wt_pos hn
  have hw : 0<1+widthL p := add_pos one_pos (widthL_pos hp)
  apply le_of_eq
  unfold slopeK
  field_simp

lemma strict_drag (hn : 0<N) (hp : 0<p.val) (hc : coeff N p=1) (hb : b< slopeK p/2)
    (hz : triangular Z) (he : Z≠0) :
    -drag p Z+4*weight N^2*curve (basic (wind p 0 Z))< -b*units Z p := by
  have h := price_le hn hp hc Z
  have hi := units_nn Z p
  have ho : 0≤other p Z := sum_nonneg fun _ _ => units_nn _ _
  rw [drag]
  rcases some_drag hz he p with h₁|h₁
  · linarith only [h,ho,mul_lt_mul_of_pos_right hb h₁]
  linarith only [h,h₁,mul_le_mul_of_nonneg_right hb.le hi]

end PL01.Family.Coin.Fixed.Core.Star
