import Papers.LensStart
/-! The sharp angle, using first-quadrant arccos as arg. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}
open InnerProductGeometry
variable {w g : E}

def turn (a l d T s W G : ℝ) :=
  arccos (bar a l d T/G) - arccos (bar a l d s/W)
    - gain a l * (theta a l d T-theta a l d s)

def terminalDirection (a l d T G : ℝ) := arccos (bar a l d T/G)+phase a l d T

structure Ends (a l d T s : ℝ) (w g : E)  : Prop extends Lens a l d T where
  hs : s ∈ Ico (0:ℝ) T
  hg : ‖g‖^2=d+l*a*T^2
  hw : ‖w‖^2=d-l*(a-l)*s^2
  dist : ‖g-w‖ ≤ l*T

namespace Ends
variable (H : Ends a l d T s w g)
include H

omit [InnerProductSpace ℝ E] in
lemma magG : √d ≤ ‖g‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_sqrt H.pos.le,H.hg]
  exact le_add_of_nonneg_right (mul_nonneg (mul_pos H.hl H.ha).le (sq_nonneg _))

omit [InnerProductSpace ℝ E] in
lemma ng : 0 < ‖g‖ := (sqrt_pos.mpr H.pos).trans_le H.magG
omit [InnerProductSpace ℝ E] in
lemma large : l*T < ‖g‖ := by
  have hh := mul_lt_mul_of_pos_right H.gap H.ht
  have hu : a*T ≤ ‖g‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _);rw [H.hg]
    linarith [H.hd]
  exact hh.trans_le hu

lemma acute : 0 < ⟪g,w⟫ := by
  have hi := pow_lt_pow_left₀ (H.dist.trans_lt H.large) (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [norm_sub_sq_real] at hi;linarith [sq_nonneg ‖w‖]
lemma nw : 0 < ‖w‖ := by
  exact pos_of_mul_pos_right (H.acute.trans_le (real_inner_le_norm _ _)) (norm_nonneg _)
lemma half : InnerProductGeometry.angle g w < π/2 :=
  arccos_lt_pi_div_two.mpr (div_pos H.acute (mul_pos H.ng H.nw))

omit [InnerProductSpace ℝ E] in
lemma phi : wall a l d T=‖g‖ • ray (terminalDirection a l d T ‖g‖) := by
  apply orient (show 0 ≤ bar a l d T from sqrt_nonneg _) (mul_pos H.ha H.ht).le H.ng
  rw [H.bs (right_mem_Icc.mpr H.ht.le),H.hg];ring

lemma chi : tangent a l d s 0=‖w‖ •
    ray (arccos (bar a l d s/‖w‖)+phase a l d s) := by
  rw [tangent,mul_zero,add_zero]
  apply orient (show 0 ≤ bar a l d s from sqrt_nonneg _) (mul_nonneg H.diff.le H.hs.1) H.nw
  rw [H.bs (Ico_subset_Icc_self H.hs),H.hw];ring

omit [InnerProductSpace ℝ E] in
lemma reduced : terminalDirection a l d T ‖g‖-phase a l d s ∈ Icc (0:ℝ) (π/2) := by
  have ht := right_mem_Icc.mpr H.ht.le
  have ho : theta a l d T ≤ arccos (bar a l d T/‖g‖) := by
    have hz : 0 ≤ theta a l d T := arcsin_nonneg.mpr (H.in_range ht).1
    have hq : theta a l d T ≤ π/2 := arcsin_le_pi_div_two _
    have hc := H.cos_eq ht
    have hi := div_le_div_of_nonneg_left (show 0 ≤ bar a l d T from sqrt_nonneg _)
      (sqrt_pos.mpr H.pos) H.magG
    rw [← hc] at hi
    simpa only [arccos_cos hz (by linarith [pi_pos] : theta a l d T ≤ π)] using
      arccos_le_arccos hi
  have hn : 0 ≤ theta a l d s := arcsin_nonneg.mpr
    (H.in_range (Ico_subset_Icc_self H.hs)).1
  have hm : theta a l d s ≤ theta a l d T := by
    apply arcsin_le_arcsin
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left H.hs.2.le (mul_pos H.ha H.kp).le) (sqrt_nonneg _)
  have hq := arccos_le_pi_div_two.mpr (div_nonneg (show 0 ≤ bar a l d T from sqrt_nonneg _) H.ng.le)
  unfold terminalDirection phase
  constructor <;> nlinarith [H.kp,H.kl]

omit H in
lemma same (a l d T s W G : ℝ) :
    terminalDirection a l d T G-phase a l d s-arccos (bar a l d s/W)
      = turn a l d T s W G := by
  unfold terminalDirection phase turn;ring

end Ends

end Interp.Anchor
end PL01.Family
