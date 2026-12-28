import Family.Active
/-! The aligned barrier has scale one and aligned both gradients. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}
variable [CompleteSpace E] {F : Smooth E} {x y : E}

namespace Pattern
variable (C : Pattern κ d r)

lemma sin_right (hc : cos C.sumAng = 0) : sin C.sumAng = 1 := by
  have hs : 0 < sin C.sumAng := Real.sin_pos_of_pos_of_lt_pi
    (add_pos_of_pos_of_nonneg C.angle_pos (arctan_nonneg.mpr C.base))
    (by unfold sumAng; linarith only [C.angle',arctan_lt_pi_div_two C.z])
  nlinarith only [hs,hc,sin_sq_add_cos_sq C.sumAng]

omit [CompleteSpace E] in
lemma upright (hc : cos C.sumAng = 0) (hP : C.P=r) (D : Axes E) (hw : 0 < w) :
    C.Z D w (C.time w)+d • C.g D w = (r*(M C.z*w)) • D.u := by
  have h : C.Z D w (C.time w)+d • C.g D w = -C.g (C.nextAxes D) (r*w) := by
    rw [C.Z_end D hw,hP,T,N,C.ang_end hw,C.next_g]
    module
  rw [h]
  simp only [g,nextAxes,Axes.flip,Axes.T,hc,C.sin_right hc]
  module

lemma angle_rel (hc : cos C.sumAng = 0) (hP : C.P=r) (hρ : C.ρ=r) :
    k κ d * C.z = κ.n * r := by
  have ht : cos (angle κ C.z C.v) = C.z/M C.z := by
    have hl : cos (C.sumAng-arctan C.z) = C.z/M C.z := by
      rw [cos_sub,hc,C.sin_right hc,sin_arctan]
      simp [M]
    rwa [sumAng,add_sub_cancel_right] at hl
  have h0 := C.coord₁
  rw [ht,hP,hρ,mul_assoc,mul_div_cancel₀ _ (Mpos _).ne'] at h0
  unfold k Param.n
  linarith only [h0]
end Pattern

namespace Tight
variable (H : Tight κ F x y)
include H

lemma speed : ‖F.g y‖ = rho κ (starZ κ)*‖F.g x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (rho_pos _ _).le (norm_nonneg _))).mp
  rw [H.active.1,Param.Q,mul_pow]

def frame : Axes E where
  e := ‖F.g x‖⁻¹ • F.g x
  u := ‖F.g y‖⁻¹ • (-F.g y)
  en := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr H.pos_grad),inv_mul_cancel₀ H.pos_grad.ne']
  un := by
    have hp := H.speed.symm ▸ mul_pos (rho_pos κ (starZ κ)) H.pos_grad
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),norm_neg,inv_mul_cancel₀ hp.ne']
  eu := by rw [real_inner_smul_left,real_inner_smul_right,inner_neg_right,H.orthogonal];ring

lemma aligned (he : M (starZ κ)*w=‖F.g x‖) :
    (zig κ).g H.frame w=F.g x := by
  change (M (starZ κ)*w) • ‖F.g x‖⁻¹ • F.g x = _
  rw [he,smul_smul,mul_inv_cancel₀ H.pos_grad.ne',one_smul]

lemma termination (hw : 0 < w) (he : M (starZ κ)*w=‖F.g x‖) :
    (zig κ).Z H.frame w ((zig κ).time w) = -(κ.d • F.g x)-F.g y := by
  have hh := (zig κ).upright (zig_cos κ) rfl H.frame hw
  rw [H.aligned he] at hh
  change _ + κ.d • F.g x = (rho κ (starZ κ)*(M (starZ κ)*w)) • ‖F.g y‖⁻¹ • (-F.g y) at hh
  have hy : 0 < ‖F.g y‖ := H.speed.symm ▸ mul_pos (rho_pos κ (starZ κ)) H.pos_grad
  rw [he,← H.speed,smul_smul,mul_inv_cancel₀ hy.ne',one_smul] at hh
  rw [eq_sub_of_add_eq hh];abel

lemma value (hw : 0 < w) (he : M (starZ κ)*w=‖F.g x‖) :
    2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2 := by
  obtain ⟨v,hv,hval⟩ := H.initial
  have hs (t : ℝ) : (t-κ.a*(zig κ).time t)^2 = κ.Q*t^2 := by
    rw [Pattern.final_w,mul_pow];rfl
  have h0 := H.gap_zero hval (hs v)
  have hh := (zig κ).edge H.frame hw (right_mem_Icc.mpr ((zig κ).time_pos hw).le)
  rw [H.aligned he,H.termination hw he] at hh
  unfold gap at h0
  have eq : (1-κ.Q)*v^2=(1-κ.Q)*w^2 := by
    linarith only [hs v,hs w,congrArg (fun t => κ.a*t) hh,congrArg (fun t => κ.a*t) h0]
  rwa [mul_left_cancel₀ (sub_pos.mpr κ.Qlt).ne' eq] at hval

lemma exists_scale : ∃ w > 0, M (starZ κ)*w=‖F.g x‖ := by
  exact ⟨_,div_pos H.pos_grad (Mpos _),mul_div_cancel₀ _ (Mpos _).ne'⟩

end Tight

def Param.energy (κ : Param) := κ.a*(1+(starZ κ)^2)/(1+κ.a*(1+(starZ κ)^2))

theorem Tight.gradient_energy (H : Tight κ F x y) :
    ‖F.g x‖^2=2*κ.energy*F.f x := by
  obtain ⟨w,hw,he⟩ := H.exists_scale
  have h := H.value hw he
  have eq : ‖F.g x‖^2=(1+(starZ κ)^2)*w^2 := by rw [← he,mul_pow,Msq]
  have ha := κ.ha
  unfold Param.energy
  field_simp
  linear_combination eq - (1+(starZ κ)^2) * h

lemma tight_slope (κ : Param) : k κ κ.d * starZ κ = κ.n*rho κ (starZ κ) :=
  (zig κ).angle_rel (zig_cos κ) rfl rfl

#print axioms Tight.gradient_energy
end PL01.Family
