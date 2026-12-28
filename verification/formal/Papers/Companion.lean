import Papers.Gate
import Papers.Truncated
/-! A strictly convex comparison objective, with the same tail as the first one. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q : ℝ} 
variable {K L σ : ℝ}

lemma grad_add {f h : E → ℝ} {u v : E} (hf : HasGradientAt f u x) (hh : HasGradientAt h v x) :
    HasGradientAt (fun y => f y+h y) (u+v) x := by
  rw [hasGradientAt_iff_hasFDerivAt,map_add]
  exact hf.hasFDerivAt.add hh.hasFDerivAt

lemma shift_grad {f : E → ℝ} {u : E} (hf : HasGradientAt f u (x-o)) :
    HasGradientAt (fun y => f (y-o)) u x := by
  have h := input_grad (x:=x) (f:=f) (v:=u) 1 o (by rw [one_smul];exact hf)
  simpa only [one_smul] using h

structure Companion (J : Smooth E) (o : E) (c σ : ℝ) : Prop where
  zero : J.f o=0
  grad0 : J.g o=0
  low : Strong J 0
  contract : ∀ x y, ‖J.g x-J.g y‖ ≤ (1-σ)*‖x-y‖
  close : ∀ y, ‖J.g y-(y-o)‖ ≤ c/8 * ‖y-o‖
  high : ∀ y, (1-c)*‖y-o‖^2 ≤ 2*J.f y
  upper : ∀ y, J.f y ≤ ‖y-o‖^2/2

namespace Gate
variable (D : Gate E K)

def shifted (o : E) (ht : 0 < t) (hC : 0 < C) (h : t+C*K ≤ 1) : Smooth E where
  f x := t/2*‖x-o‖^2+C*D.f (x-o)
  g x := t • (x-o)+C • D.g (x-o)
  grad x := by
    apply shift_grad (f:=fun v => t/2*‖v‖^2+C*D.f v)
    apply grad_add _ (scalar_grad (D.grad _) _)
    rw [hasGradientAt_iff_hasFDerivAt]
    convert! ((hasFDerivAt_id (𝕜:=ℝ) (x-o)).norm_sq.const_mul (t/2)) using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
    ring
  lip x y := by
    rw [add_sub_add_comm,← smul_sub,← smul_sub,sub_sub_sub_cancel_right]
    apply le_trans (norm_add_le _ _)
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht,abs_of_pos hC]
    have hh := D.lip (x-o) (y-o)
    rw [sub_sub_sub_cancel_right] at hh
    linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (x-y)),mul_le_mul_of_nonneg_left hh hC.le]

end Gate
end PL01.Family.Ties
