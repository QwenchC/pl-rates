import Papers.FlintPressure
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

def budget (L : ℝ) := 8+L*(force L+3*L)

lemma budget_pos (hl : 0<L) : 0<budget L := by unfold budget force factor cost pad; positivity

namespace Duo
variable (U : Duo T q δ L β τ F X D H)
include U

lemma upper_q :
    ⟪deltaG F D H p,vectors F H q⟫≤L*(force L+3*L)*spread K₀ δ L τ F D H := by
  have hl := U.data.lp
  have hs := U.spread_nn
  have hp := U.data.one_pos _ U.data.pi
  have hq := U.data.one_pos _ U.data.qi
  have hw := U.data.weight _ U.data.qi
  have ha := mul_le_mul_of_nonneg_left U.before hp.le
  have hb := mul_le_mul ((abs_le.mp (U.data.high p)).2)
    (show 2*joint K₀ δ F D H+penalty N L τ (weight F D p)≤3*spread K₀ δ L τ F D H by
      linarith only [U.joint_le,U.pen_le]) (by have := U.loss_pos;have := penalty_nn N L τ (weight F D p); positivity) hl.le
  have hc : weights K₀ δ q*⟪deltaG F D H p,vectors F H q⟫≤
      (force L+3*L)*spread K₀ δ L τ F D H := by linarith only [U.combined,ha,hb]
  have hf : 0≤force L := by unfold force factor cost pad; positivity
  apply le_of_mul_le_mul_left _ hq
  linarith only [hc,mul_le_mul_of_nonneg_right hw
    (mul_nonneg (show 0≤force L+3*L by positivity) hs)]

lemma two_sides :
    τ*(crossing (K₀.scheme δ) p q (record F D)+crossing (K₀.scheme δ) p q (record F H))≤
    budget L*spread K₀ δ L τ F D H := by
  have he : crossing (K₀.scheme δ) p q (record F D)-crossing (K₀.scheme δ) p q (record F H)=
      ⟪deltaG F D H p,arm K₀ δ F D⟫-⟪deltaG F D H q,arm K₀ δ F D⟫ := by
    rw [inner_cross,inner_cross,U.arm_eq,deltaG,deltaG,arm]
    simp only [inner_sub_left]
    ring
  have h := U.charge_both q _ U.arm_le
  have h₁ := mul_le_mul_of_nonneg_left (neg_le_abs ⟪deltaG F D H q,arm K₀ δ F D⟫) U.pos.le
  have h₂ := mul_nonpos_of_nonneg_of_nonpos U.pos.le U.side
  rw [budget]
  linarith only [U.joint_le,U.pen_le,U.upper_q,U.before,U.after,h,h₁,h₂,congrArg (τ*·) he]
end Duo

end PL01.Family.Coin.Fixed.Core.Star.Fair
