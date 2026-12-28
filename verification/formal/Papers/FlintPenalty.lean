import Papers.FlintDelta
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

def penalty (N : ℕ) (L τ w : ℝ) := scale L N^2*(τ*w)^2
lemma penalty_nn (N : ℕ) (L τ w : ℝ) : 0≤penalty N L τ w :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

namespace Duo
variable (U : Duo T q δ L β τ F X D H)
include U

lemma charge_both (i : Ix N) (Z : E) (hZ : ‖Z‖≤L*weight F D p) :
    τ*|⟪deltaG F D H i,Z⟫|≤penalty N L τ (weight F D p) := by
  have hs := scale_big U.data.lp N
  have hl : L≤ scale L N := by linarith only [hs,U.data.lp]
  have hw := weight_nn F D p
  have ht := U.pos
  have hp := scale_pos U.data.lp N
  have he := hZ.trans (mul_le_mul_of_nonneg_right hl hw)
  refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (U.vel_bound i) he (norm_nonneg _) (by positivity))) ht.le).trans_eq ?_
  rw [penalty]
  ring

lemma pen (i : Ix N) :
    ‖deltaG F D H i‖^2≤penalty N L τ (weight F D p) := by
  have e := pow_le_pow_left₀ (norm_nonneg _) (U.vel_bound i) 2
  rw [mul_pow] at e
  exact e

lemma difference :
    tip F (positions F D p.val)-tip F (positions F H p.val)=
      (2*τ) • arm K₀ δ F D+deltaG F D H p := by
  rw [tip,tip,add_sub_add_comm,U.positions_diff]
  rfl

lemma fees : Supports F := U.law.law.fees (sq_pos_of_pos U.data.dt)

lemma both : fee F (positions F D p.val) (positions F H p.val)+
      fee F (positions F H p.val) (positions F D p.val)=
    -(2*τ*⟪deltaG F D H p,arm K₀ δ F D⟫)-‖deltaG F D H p‖^2 := by
  have h : ∀ x y : E, fee F x y+fee F y x= -⟪negGrad F x-negGrad F y,tip F x-tip F y⟫ := by
    intro x y
    simp only [fee,tip,inner_sub_left,inner_sub_right]
    ring
  rw [h,U.difference]
  change -⟪deltaG F D H p,_⟫=_
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

lemma side : ⟪deltaG F D H p,arm K₀ δ F D⟫≤0 := by
  have hs := U.fees (positions F D p.val) (positions F H p.val)
  have ht := U.fees (positions F H p.val) (positions F D p.val)
  apply nonpos_of_mul_nonpos_right _ U.pos
  linarith only [U.both,hs,ht,sq_nonneg ‖deltaG F D H p‖]

lemma short :
    fee F (positions F D p.val) (positions F H p.val)+
      fee F (positions F H p.val) (positions F D p.val)≤2*penalty N L τ (weight F D p) := by
  have h := U.charge_both p _ U.arm_le
  have q := mul_le_mul_of_nonneg_left (neg_le_abs ⟪deltaG F D H p,arm K₀ δ F D⟫) U.pos.le
  linarith only [U.both,h,q,sq_nonneg ‖deltaG F D H p‖]
end Duo

end PL01.Family.Coin.Fixed.Core.Star.Fair
