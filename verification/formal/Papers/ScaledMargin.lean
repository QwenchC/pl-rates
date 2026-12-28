import Papers.MixData
/-! A final global scaling is available away from the inner core. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q θ : ℝ} {Y : E} 
variable {K L : ℝ}
variable {σ ε : ℝ}
variable [CompleteSpace V] {W : V →L[ℝ] E}
open ContinuousLinearMap

namespace Matched
variable (D : Matched F J o x p ℓ H Q c σ R Y θ)
include D

lemma outer (P : Limits ℓ σ R ε K d c) (hl : ℓ < 0) :
    ∃ (A : Smooth E) (a p' : ℝ), a ∈ Ioo (0:ℝ) 1 ∧ p < a*p' ∧ 0 < p' ∧
      Admissible A p' ℓ ∧ ∀ v, a*A.f v = avg F J ε (x+v) := by
  let a := 1-σ*ε
  have hε := P.amount.1
  have hσ := D.spos.1
  have he : ε ∈ Icc (0:ℝ) 1 := ⟨hε.le,P.cap⟩
  have ha : 0 < a := by unfold a;nlinarith [P.cap,D.spos.2]
  have ha1 : a < 1 := sub_lt_self _ (mul_pos hσ hε)
  let L : Regular E a := ⟨avg F J ε,field F J ε,avg_grad _ _ _,fun u v => D.contract he v u⟩
  let B := L.scale ha le_rfl
  let A : Smooth E := {
    f := fun y => B.f (x+y)
    g := fun y => B.g (x+y)
    grad := fun y => by
      have h := shift_grad (x:=y) (o:=-x) (f:=B.f) (u:=B.g (x+y))
        (by rw [sub_neg_eq_add,add_comm];exact B.grad _)
      simpa only [sub_neg_eq_add,add_comm _ x] using h
    lip := fun y z => by simpa only [add_sub_add_left_eq_sub] using B.lip (x+y) (x+z) }
  let p' := (p+c*ε/2)/a
  have hp : p < a*p' := by
    unfold p'
    rw [mul_div_cancel₀ _ ha.ne']
    exact lt_add_of_pos_right _ (half_pos (mul_pos D.cpos.1 hε))
  have hp' : 0 < p' := pos_of_mul_pos_right (D.pad.hp.1.trans hp) ha.le
  have hval (v) : a*A.f v=avg F J ε (x+v) := mul_inv_cancel_left₀ ha.ne' _
  refine ⟨A,a,p',⟨ha,ha1⟩,hp,hp',⟨?_,?_,?_,?_⟩,hval⟩
  · intro y
    change 2*((p+c*ε/2)/a)*(a⁻¹*avg F J ε (x+y)) ≤ ‖a⁻¹ • field F J ε (x+y)‖^2
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    field_simp
    linarith only [D.test (t:=ε) ⟨hε.le,P.amount.2⟩ (x+y)]
  · intro y z
    change a⁻¹*avg F J ε (x+y)+⟪a⁻¹ • field F J ε (x+y),z-y⟫+_ ≤ a⁻¹*avg F J ε (x+z)
    have hh := D.lower he (x+y) (x+z)
    rw [add_sub_add_left_eq_sub] at hh
    have he' : a*ℓ ≤ (1-ε)*ℓ := mul_le_mul_of_nonpos_right (by
      unfold a; nlinarith [D.spos.2]) hl.le
    rw [real_inner_smul_left]
    field_simp
    linarith only [hh,mul_le_mul_of_nonneg_right he' (sq_nonneg ‖z-y‖)]
  · intro y
    exact nonneg_of_mul_nonneg_right ((hval y).symm ▸ D.nn he _) ha
  refine ⟨o-x,?_⟩
  apply mul_left_cancel₀ ha.ne'
  rw [hval,add_sub_cancel,mul_zero]
  have h0 := D.upper he o
  rw [sub_self,norm_zero] at h0
  linarith only [h0,D.nn he o]
end Matched

end PL01.Family.Ties
