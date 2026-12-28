import Papers.ShieldAngle
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
variable {ν : ℝ}

omit [CompleteSpace E]
lemma cord (A X : E) : ‖X-across A X‖=|along A X| *‖A‖ := by
  rw [across,sub_sub_cancel,norm_smul,Real.norm_eq_abs]
lemma near (h : Tiny ξ A X) (hx : 1 ≤ ‖A‖) :
    ‖X-across A X‖ ≤ ξ*‖X‖ := by
  have hh : 0 < ‖A‖ := by linarith only [hx]
  rw [cord,along,real_inner_self_eq_norm_sq,abs_div,abs_of_nonneg (sq_nonneg ‖A‖)]
  apply le_trans _ h
  rw [show |⟪A,X⟫|/‖A‖^2*‖A‖=|⟪A,X⟫|/‖A‖ by field_simp]
  exact div_le_self (abs_nonneg _) hx

lemma across_length (h : Tiny ξ A X) (hx : 1 ≤ ‖A‖) (ht : ξ ≤ 1/2) :
    ‖X‖ ≤ 2*‖across A X‖ := by
  linarith only [norm_le_norm_sub_add X (across A X),near h hx,
    mul_le_mul_of_nonneg_right ht (norm_nonneg X)]

lemma fit_near (h : |⟪A,X⟫| ≤ ξ*‖A‖) (hp : 0 ≤ ξ) : ‖X-across A X‖ ≤ ξ := by
  rw [cord]
  rcases (norm_nonneg A).eq_or_lt with he|he
  · rwa [←he,mul_zero]
  rw [along,real_inner_self_eq_norm_sq,abs_div,abs_of_nonneg (sq_nonneg ‖A‖),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h he.le]

lemma off_eq (A X : E) : ⟪across A X,A⟫=0 := by
  rcases (norm_nonneg A).eq_or_lt with he|he
  · rw [norm_eq_zero.mp he.symm,inner_zero_right]
  rw [real_inner_comm]
  exact across_orth (by rw [real_inner_self_eq_norm_sq];positivity) _

lemma off_keep (hx : ⟪X,Y⟫=0) (ha : ⟪A,Y⟫=0) : ⟪across A X,Y⟫=0 := by
  rw [across,inner_sub_left,real_inner_smul_left,hx,ha,mul_zero,sub_zero]

lemma off_lift (hx : ⟪Y,across A X⟫=0) (ha : ⟪Y,A⟫=0) : ⟪Y,X⟫=0 := by
  rw [across,inner_sub_right,real_inner_smul_right,ha,mul_zero,sub_zero] at hx
  exact hx

theorem erase (hx : ⟪A,X⟫=0) (hu : ⟪U,A⟫=0) (hv : ⟪U,B⟫=0)
    (hb : 1 ≤ ‖across A B‖) (ht : Tiny (2*ξ) B X)
    (hg : Tiny (3*ξ) U X) (hp : 0 ≤ ξ) (he : ξ ≤ 1/100) :
    ∃ J, ⟪J,A⟫=0 ∧ ⟪J,X⟫=0 ∧ ⟪J,B⟫=0 ∧ ‖U-J‖ ≤ 6*ξ := by
  let P := across A B
  let Z := across P X
  have hk : ⟪P,A⟫=0 := off_eq _ _
  have ha : ⟪X,A⟫=0 := (real_inner_comm _ _).trans hx
  have hz : ⟪Z,A⟫=0 := off_keep ha hk
  have hq : ⟪Z,P⟫=0 := off_eq _ _
  have hw : ⟪U,P⟫=0 := by simp only [P,across,inner_sub_right,real_inner_smul_right,hu,hv];ring
  have hj : ⟪across Z U,P⟫=0 := off_keep hw hq
  have hi : ⟪across Z U,A⟫=0 := off_keep hu hz
  refine ⟨across Z U,hi,off_lift (X:=X) (off_eq _ _) hj,off_lift hj hi,?_⟩
  have hv' : Tiny (2*ξ) P X := by
    unfold Tiny P
    rw [across,inner_sub_left,real_inner_smul_left,hx,mul_zero,sub_zero]
    exact ht
  have hlen : ‖X‖ ≤ 2*‖Z‖ := across_length hv' hb (by linarith only [he])
  apply fit_near _ (by positivity)
  have hi' : ⟪Z,U⟫=⟪U,X⟫ := by
    rw [real_inner_comm U Z,show Z=across P X from rfl,across,inner_sub_right,
      real_inner_smul_right,hw,mul_zero,sub_zero]
  rw [hi']
  unfold Tiny at hg
  linarith only [hg,mul_le_mul_of_nonneg_left hlen hp]

end Arc.Shield

end Coin.Trails
end PL01.Family
