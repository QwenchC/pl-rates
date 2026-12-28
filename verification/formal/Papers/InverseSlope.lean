import Papers.AngularDomain
import Papers.Irregular
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Saturated
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {F G : Smooth E} {x y : E}

lemma differential (J : Inverse F α) (hd : DifferentiableAt ℝ F.g x) :
    DifferentiableAt ℝ (raised J).g (x-α • F.g x) := by
  let u := x-α • F.g x
  have hg : LipschitzWith 1 F.g := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [dist_eq_norm,dist_eq_norm]
    simpa using F.lip v w
  have ht : ‖fderiv ℝ F.g x‖ ≤ 1 := hd.hasFDerivAt.le_of_lipschitz hg
  have hs : ‖α • fderiv ℝ F.g x‖ < 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos J.pos]
    exact (mul_le_of_le_one_right J.pos.le ht).trans_lt J.lt
  let T := ContinuousLinearEquiv.ofUnit (Units.oneSub _ hs)
  have hf : HasFDerivAt (fun v => v-α • F.g v) (T : E →L[ℝ] E) (J.P u) := by
    rw [show J.P u=x from J.right x]
    exact (hasFDerivAt_id _).sub (hd.hasFDerivAt.const_smul α)
  have he : Continuous J.g := by
    have hl : LipschitzWith ⟨1/(1-α),by have := sub_pos.mpr J.lt;positivity⟩ J.g := by
      apply LipschitzWith.of_dist_le_mul
      intro v w
      rw [dist_eq_norm,dist_eq_norm]
      exact J.lip v w
    exact hl.continuous
  have hc : Continuous J.P := by
    rw [show J.P=(fun v => v+α • J.g v) from funext J.eqn]
    fun_prop
  have hi : DifferentiableAt ℝ J.P u :=
    (hf.of_local_left_inverse (hc.continuousAt (x:=u)) (Eventually.of_forall
      (fun v => show J.P v-α • F.g (J.P v)=v from sub_eq_iff_eq_add.mpr (J.eqn v)))).differentiableAt
  have h : DifferentiableAt ℝ F.g (J.P u) := by rw [show J.P u=x from J.right x];exact hd
  exact (h.comp u hi).fun_const_smul (1-α)

lemma strict_inverse (J : Inverse F α) (u y : E)
    (he : F.f y=J.f u+‖y-u‖^2/(2*α)) : y=J.P u := by
  let v := y-J.P u
  have h := (abs_le.mp (F.quadratic (J.P u) v)).2
  rw [show J.P u+v=y by unfold v; abel] at h
  have h' : y-u = v+α • J.g u := by rw [← J.center];unfold v;abel
  change F.f y-F.f (J.P u)-⟪J.g u,v⟫ ≤ _ at h
  rw [h',norm_add_sq_real,real_inner_smul_right,real_inner_comm (J.g u) v,
    norm_smul,Real.norm_eq_abs,abs_of_pos J.pos] at he
  unfold Inverse.f at he
  have := J.pos
  field_simp at he
  by_contra hne
  have hv : 0 < ‖v‖^2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  linarith only [he,mul_le_mul_of_nonneg_left h J.pos.le,mul_pos (sub_pos.mpr J.lt) hv]

end Relative.Saturated
end PL01.Family
