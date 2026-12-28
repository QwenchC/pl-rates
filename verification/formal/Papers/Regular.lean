import Family.FullLine
/-! Scaling and two quadratic estimates for a prescribed gradient bound. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q : ℝ} 
variable {K L : ℝ}

lemma scalar_grad {f : E → ℝ} {v : E} (h : HasGradientAt f v x) (a : ℝ) :
    HasGradientAt (fun y => a*f y) (a • v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! h.hasFDerivAt.const_smul a using 1
  ext u
  simp [InnerProductSpace.toDual_apply_apply]

lemma input_grad {f : E → ℝ} {v : E} (a : ℝ) (o : E)
    (h : HasGradientAt f v (a • (x-o))) :
    HasGradientAt (fun y => f (a • (y-o))) (a • v) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hs := ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const o).const_smul a
  convert! h.hasFDerivAt.comp x hs using 1
  ext u
  simp [InnerProductSpace.toDual_apply_apply]

structure Regular (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : ℝ) where
  f : E → ℝ
  g : E → E
  grad : ∀ x, HasGradientAt f (g x) x
  lip : ∀ x y, ‖g x-g y‖ ≤ K*‖x-y‖

namespace Regular
variable (D : Regular E K)

def scale (ha : 0 < a) (hk : K ≤ a) : Smooth E where
  f x := a⁻¹ * D.f x
  g x := a⁻¹ • D.g x
  grad x := scalar_grad (D.grad x) _
  lip x y := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha]
    exact (D.lip x y).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

lemma quad (hK : 0 < K) (x y : E) :
    |D.f y-D.f x-⟪D.g x,y-x⟫| ≤ K/2*‖y-x‖^2 := by
  have h := (D.scale hK le_rfl).quadratic x (y-x)
  simp only [scale,add_sub_cancel,real_inner_smul_left,← mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr hK),inv_mul_le_iff₀ hK] at h
  linarith only [h]

lemma self (hK : 0 < K) (hn : ∀ x, 0 ≤ D.f x) (x : E) :
    ‖D.g x‖^2 ≤ 2*K*D.f x := by
  have h := upper_quad (D.scale hK le_rfl) x (x-(D.scale hK le_rfl).g x)
  simp only [scale,sub_self,norm_zero,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  have he := mul_nonneg (inv_pos.mpr hK).le (hn (x-K⁻¹ • D.g x))
  field_simp at h he
  linarith only [h,mul_le_mul_of_nonneg_left he hK.le]

end Regular

end PL01.Family.Ties
