import Family.FullLine
/-! Two global quadratic supports imply a nonexpansive gradient. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}

structure Sandwich (ℓ : ℝ) (f : E → ℝ) (g : E → E) : Prop where
  lo : ∀ x y, f x+⟪g x,y-x⟫+ℓ/2*‖y-x‖^2 ≤ f y
  hi : ∀ x y, f y ≤ f x+⟪g x,y-x⟫+‖y-x‖^2/2

namespace Sandwich
variable {f : E → ℝ} {g : E → E} (D : Sandwich ℓ f g)
include D

lemma mono (x y : E) : ℓ*‖x-y‖^2 ≤ ⟪g x-g y,x-y⟫ := by
  have h1 := D.lo x y
  rw [norm_sub_rev,← neg_sub x y,inner_neg_right] at h1
  rw [inner_sub_left]
  linarith only [h1,D.lo y x]

lemma strong_lower (hl : -1 ≤ ℓ) (x y : E) :
    f x+⟪g x,y-x⟫-‖y-x‖^2/2 ≤ f y := by
  linarith only [D.lo x y,mul_le_mul_of_nonneg_right hl (sq_nonneg ‖y-x‖)]

lemma midpoint (hl : -1 ≤ ℓ) (x y : E) :
    f x+⟪g x,y-x⟫-‖y-x‖^2/2 + ‖g x-g y-(y-x)‖^2/4 ≤ f y := by
  let v := (1/2:ℝ) • (g x-g y-(y-x))
  have h1 := D.strong_lower hl x (y+v)
  have h2 := D.hi y (y+v)
  rw [add_sub_cancel_left] at h2
  rw [show y+v-x=y-x+v by abel,inner_add_right,norm_add_sq_real] at h1
  have h3 : ⟪g x-g y-(y-x),v⟫ = ‖g x-g y-(y-x)‖^2/2 := by
    unfold v
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq];ring
  rw [inner_sub_left,inner_sub_left] at h3
  have h4 : ‖v‖^2=‖g x-g y-(y-x)‖^2/4 := by
    unfold v
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs];ring
  linarith only [h1,h2,h3,h4]

lemma lip (hl : -1 ≤ ℓ) (x y : E) : ‖g x-g y‖ ≤ ‖x-y‖ := by
  have h1 := D.midpoint hl x y
  have h2 := D.midpoint hl y x
  rw [show g y-g x-(x-y) = -(g x-g y-(y-x)) by abel,norm_neg,norm_sub_rev x y,
    ← neg_sub y x,inner_neg_right] at h2
  rw [norm_sub_sq_real (g x-g y) (y-x),inner_sub_left] at h1 h2
  rw [norm_sub_rev x y]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  linarith only [h1,h2]

variable [CompleteSpace E]

def smooth (H : Sandwich ℓ f g) (hl : -1 ≤ ℓ) : Smooth E where
  f := f
  g := g
  lip := H.lip hl
  grad := grad_of_cones (H.lip hl) H.hi

lemma local_one (hl : -1 ≤ ℓ) (hn : ∀ y, 0 ≤ f y)
    (hp : ∀ y, 2*p*f y ≤ ‖g y‖^2) : Remote.Local p ℓ 1 f g :=
  ⟨hn,fun y => by simpa using hp y,(D.smooth hl).grad,fun x y _ => by simpa using D.lip hl x y,
    fun x y _ => by simpa using D.mono x y⟩

end Sandwich

end PL01.Family.Ties
