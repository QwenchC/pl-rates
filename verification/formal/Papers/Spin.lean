import Papers.HaarSpace
/-! Paper V. Plane rotations written in the ambient Hilbert space.
These rotations produce the inverse projection moments by differentiation. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ff : FiniteDimensional ℝ E]

variable {a b x y : E} {θ t ε : ℝ} {m n : ℕ}


structure Axes (a b : E) : Prop where
  unitA : ‖a‖=1
  unitB : ‖b‖=1
  zero : ⟪a,b⟫=0

def left (θ : ℝ) (a b x : E) := cos θ*⟪a,x⟫-sin θ*⟪b,x⟫
def right (θ : ℝ) (a b x : E) := sin θ*⟪a,x⟫+cos θ*⟪b,x⟫
def spin (θ : ℝ) (a b x : E) :=
  x+(left θ a b x-⟪a,x⟫) • a+(right θ a b x-⟪b,x⟫) • b

omit ff

@[simp] lemma spin_zero (a b x : E) : spin 0 a b x=x := by simp [spin,left,right]

lemma left_rate (θ : ℝ) (a b x : E) :
    HasDerivAt (fun t => left t a b x) (-right θ a b x) θ := by
  simpa only [left,right,neg_add,neg_mul,sub_eq_add_neg] using
    (((Real.hasDerivAt_cos θ).mul_const ⟪a,x⟫).fun_sub
      ((Real.hasDerivAt_sin θ).mul_const ⟪b,x⟫))

lemma right_rate (θ : ℝ) (a b x : E) :
    HasDerivAt (fun t => right t a b x) (left θ a b x) θ := by
  simpa only [left,right,neg_mul,sub_eq_add_neg] using
    (((Real.hasDerivAt_sin θ).mul_const ⟪a,x⟫).fun_add
      ((Real.hasDerivAt_cos θ).mul_const ⟪b,x⟫))

namespace Axes
variable (H : Axes a b)
include H

lemma first (t : ℝ) (x : E) : ⟪a,spin t a b x⟫=left t a b x := by
  rw [spin,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    H.zero,real_inner_self_eq_norm_sq,H.unitA]
  ring
lemma second (t : ℝ) (x : E) : ⟪b,spin t a b x⟫=right t a b x := by
  rw [spin,inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm a b,H.zero,real_inner_self_eq_norm_sq,H.unitB]
  ring

lemma norm (t : ℝ) (x : E) : ‖spin t a b x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [spin,norm_add_sq_real,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm a x,real_inner_comm b x,H.zero,norm_smul,H.unitA,H.unitB,
    Real.norm_eq_abs,mul_one,sq_abs,left,right]
  linear_combination (⟪a,x⟫^2+⟪b,x⟫^2)*Real.sin_sq_add_cos_sq t

omit H in
def rotation (H : Axes a b) (t : ℝ) : E →ₗᵢ[ℝ] E where
  toFun := spin t a b
  norm_map' := H.norm t
  map_add' x y := by simp only [spin,left,right,inner_add_right];module
  map_smul' r x := by simp only [spin,left,right,real_inner_smul_right,RingHom.id_apply];module

include ff

omit H in
def turn (H : Axes a b) (t : ℝ) : Rot E :=
  pack ((H.rotation t).toLinearIsometryEquiv rfl)

lemma apply_turn (t : ℝ) (x : E) : act (H.turn t) x=spin t a b x := by
  rw [turn,act_pack];rfl

end Axes

end PL01.Family.Relative.OneQuery.Haar
