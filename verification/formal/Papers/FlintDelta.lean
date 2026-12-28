import Papers.FlintSeparation
import Papers.FlintSizes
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

namespace Duo
variable (U : Duo T q δ L β τ F X D H)
include U

lemma prefix_bound (i : Ix N) (hi : i≠p) (j : Ix N) : |D i j|≤3*L := by
  have h₁ := U.data.coeff i j
  have h₂ := U.data.coefH i j
  rw [U.plus]
  simp only [side,Pi.add_apply,Pi.smul_apply,smul_eq_mul,row,ite_eq_right hi,mul_zero,add_zero]
  have ht := U.order.trans U.small
  have h := mul_le_mul ht h₂ (abs_nonneg _) zero_le_one
  have he : |β*tweak K₀ p q δ i j|≤L := by
    rw [abs_mul,abs_of_pos U.down];simpa only [one_mul] using h
  exact (abs_add_le _ _).trans (by linarith only [he,h₁,U.data.lp])

lemma arm_move : ‖deltaG F D H p‖≤2*τ*‖arm K₀ δ F D‖ := by
  rw [deltaG,grad_eq,grad_eq]
  have h := neg_lip F (positions F D p.val) (positions F H p.val)
  rwa [U.positions_diff,norm_smul,Real.norm_eq_abs,abs_of_pos (by have := U.pos;positivity : 0<2*τ)] at h

lemma size (i : Ix N) :
    ‖positions F D i.val-positions F H i.val‖≤ scale L i.val*(τ*weight F D p) := by
  have hL := U.data.lp
  have ht := U.pos
  have hW := weight_nn F D p
  have h₀ := mul_nonneg ht.le hW
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rcases lt_trichotomy i p with h|h|h
    · rw [U.prior h,sub_self,norm_zero]
      exact mul_nonneg (scale_pos hL _).le h₀
    · subst i
      rw [U.positions_diff,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0<2*τ by positivity)]
      linarith only [mul_le_mul_of_nonneg_right (scale_big hL p.val) h₀,
        mul_le_mul_of_nonneg_left U.arm_le ht.le]
    have hi : 0< i.val := lt_of_le_of_lt (Nat.zero_le p.val) h
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    let v : Ix N := ⟨j,by omega⟩
    have hv : v< i := show j< i.val by omega
    have h₁ : ‖positions F D j-positions F H j‖≤ scale L j*(τ*weight F D p) := ih v hv
    have h₂ (l : Ix N) (hl : l< i) :
        ‖vectors F D l-vectors F H l‖≤ scale L j*(τ*weight F D p) := by
      rw [grad_eq,grad_eq]
      exact (neg_lip F _ _).trans ((ih l hl).trans
        (mul_le_mul_of_nonneg_right (scale_grows hL (by have hh : l.val< i.val := hl;omega)) h₀))
    have h₃ := diff_span U.data.card (mul_nonneg (scale_pos hL _).le h₀)
      i (U.match_row h.ne') (U.prefix_bound i h.ne') h₂
    rw [pos_next F D hj,pos_next F H hj,add_sub_add_comm,hj]
    apply (norm_add_le _ _).trans
    have hm := (delta_tip F D H j).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
    refine (add_le_add hm h₃).trans ?_
    simp only [scale,pow_succ,growth]
    exact le_of_eq (by ring)

lemma vel_bound (i : Ix N) :
    ‖deltaG F D H i‖≤ scale L N*(τ*weight F D p) := by
  rw [deltaG,grad_eq,grad_eq]
  exact (neg_lip F _ _).trans ((U.size i).trans
    (mul_le_mul_of_nonneg_right (scale_grows U.data.lp (Nat.le_of_lt_succ i.isLt))
      (mul_nonneg U.pos.le (weight_nn _ _ _))))

end Duo

end PL01.Family.Coin.Fixed.Core.Star.Fair
