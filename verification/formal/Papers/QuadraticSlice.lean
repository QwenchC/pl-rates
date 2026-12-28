import Papers.QuadraticKernel
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Quadratic
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {F G : Smooth E} {x y : E} {c : ℝ} {V : ℕ → E} {R : E → E}

open Metric Submodule
variable {A : E →ₗ[ℝ] E}
variable {q : ℝ} {o : E} {N : ℕ}

open PL01.Family.Lift
variable (J : D →ₗᵢ[ℝ] E)

def slice (F : Smooth E) : Smooth D where
  f x := F.f (J x)
  g x := project J (F.g (J x))
  grad x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    convert (F.grad (J x)).hasFDerivAt.comp x
      (J.toContinuousLinearMap.hasFDerivAt (x:=x)) using 1
    all_goals try rfl
    ext u
    simp only [ContinuousLinearMap.comp_apply,InnerProductSpace.toDual_apply_apply]
    rw [real_inner_comm,← dual,real_inner_comm]
    rfl
  lip x y := by
    rw [← map_sub]
    exact (project_bound _ _).trans ((F.lip _ _).trans (by rw [← map_sub,J.norm_map]))

variable (Q : Hessian F A) (hr : ∀ x, ∃ u, J u=F.g x)
include hr
lemma slice_pl (hp : PL F p) : PL (slice J F) p := by
  intro x
  change 2*p*F.f (J x) ≤ ‖project J (F.g (J x))‖^2
  obtain ⟨u,hu⟩ := hr (J x)
  rw [← hu,back,← J.norm_map u,hu]
  exact hp _

include Q
lemma slice_mem (x : E) : (slice J F).f (project J x)=F.f x ∧
    (slice J F).g (project J x)=project J (F.g x) := by
  have ha (y : E) : ⟪F.g y,rest J x⟫=0 := by
    obtain ⟨u,hu⟩ := hr y
    rw [← hu,ortho]
  have hb : A (rest J x)=0 := by
    apply ext_inner_right ℝ
    intro u
    rw [inner_zero_left,symmetric Q,← sub_zero u,difference Q,inner_sub_left,ha,ha,sub_zero]
  have ht : J (project J x)+rest J x=x := add_sub_cancel _ _
  have hx := taylor Q (J (project J x)) (rest J x)
  have hg := Q (J (project J x)) (rest J x)
  rw [ht,hb,ha,inner_zero_left,add_zero,zero_div,add_zero] at hx
  rw [ht,hb,add_zero] at hg
  exact ⟨hx.symm,congrArg (project J) hg.symm⟩

omit hr in
lemma slice_strong (hc : ∀ v, p*‖J v‖^2≤⟪A (J v),J v⟫) : Strong (slice J F) p := by
  intro x y
  change F.f (J x) + ⟪project J (F.g (J x)),y-x⟫ + p/2*‖y-x‖^2 ≤ F.f (J y)
  rw [real_inner_comm,← dual,real_inner_comm]
  have ht := taylor Q (J x) (J (y-x))
  rw [show J x+J (y-x)=J y by rw [map_sub,add_sub_cancel]] at ht
  have he := hc (y-x)
  rw [J.norm_map] at he
  linarith only [ht,he]

end Relative.Quadratic
end PL01.Family
