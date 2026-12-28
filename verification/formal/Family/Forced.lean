import Family.Sweep
/-! Two consecutive equalities determine the direction of the third gradient. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}
variable [CompleteSpace E] {F : Smooth E} {x y : E}

namespace Tight
variable (H : Tight κ F x y)
include H

lemma at_origin (hw : 0 < w) (he : M (starZ κ)*w=‖F.g x‖) :
    ⟪F.g x,(zig κ).T H.frame w 0⟫ = -w := by
  let C := zig κ
  rw [← H.aligned he, C.start_frame H.frame,Pattern.T,C.ang_start hw,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    H.frame.Tnorm,real_inner_comm (H.frame.T _),H.frame.TN]
  ring

lemma tangent (hw : 0 < w) (he : M (starZ κ)*w=‖F.g x‖) {v : E}
    (hv : 2*F.f (x+v)=2*F.f x+2*⟪F.g x,v⟫+‖v‖^2) :
    ⟪v,(zig κ).T H.frame w 0⟫ ≤ 0 := by
  let C := zig κ
  let J (t : ℝ) := (w-κ.a*t)^2/κ.a+‖F.g x+v-C.Z H.frame w t‖^2
  have ha := κ.ha
  have hm : J 0=2*F.f (x+v) := by
    rw [hv]
    unfold J
    rw [C.Z_start H.frame hw,sub_zero,norm_add_sq_real]
    field_simp
    linarith only [H.value hw he]
  have hmin : IsMinOn J (Icc 0 (C.time w)) 0 := by
    intro t ht
    rcases ht.1.eq_or_lt with h|h
    · rw [h];exact le_refl (J t)
    have hq := H.sweep hw he ⟨h,ht.2⟩ (x+v)
    rw [show x+v-center F x (C.Z H.frame w t)=F.g x+v-C.Z H.frame w t by unfold center;abel] at hq
    exact hm.le.trans hq
  have ht := C.time_pos hw
  have hp : HasDerivAt (fun t => w-κ.a*t) (-κ.a) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul κ.a).const_sub w
  have hd := (((hp.pow 2).div_const κ.a).hasDerivWithinAt (s:=Icc 0 (C.time w))).add
    (((C.ZderOn H.frame hw (left_mem_Icc.mpr ht.le)).const_sub (F.g x+v)).norm_sq)
  have h0 := right_test (le_refl _) ht hd hmin
  have hg : ⟪F.g x,C.T H.frame w 0⟫ = -w := H.at_origin hw he
  simp only [C.Z_start H.frame hw,sub_zero,mul_zero,inner_neg_right,inner_add_left,
    hg,show 2-1=1 by rfl,pow_one,Nat.cast_ofNat] at h0
  field_simp at h0
  change ⟪v,C.T H.frame w 0⟫ ≤ 0
  linarith only [h0]

lemma face {v : E} (hv : 2*F.f (x+v)=2*F.f x+2*⟪F.g x,v⟫+‖v‖^2) :
    0 ≤ rho κ (starZ κ)*⟪v,F.g x⟫+starZ κ*⟪v,F.g y⟫ := by
  obtain ⟨w,hw,he⟩ := H.exists_scale
  have h := H.tangent hw he hv
  rw [Pattern.T,Pattern.ang_start _ hw,Axes.T,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,cos_arctan,sin_arctan] at h
  change -(1/M (starZ κ))*⟪v,‖F.g x‖⁻¹ • F.g x⟫+
    (starZ κ/M (starZ κ))*⟪v,‖F.g y‖⁻¹ • (-F.g y)⟫ ≤ 0 at h
  have hm := Mpos (starZ κ)
  have hx := H.pos_grad
  have hr := rho_pos κ (starZ κ)
  rw [real_inner_smul_right,real_inner_smul_right,inner_neg_right,H.speed] at h
  field_simp at h
  linarith only [h]

variable {z : E}
lemma inner_third (J : Tight κ F y z) :
    κ.Q*‖F.g x‖^2 ≤ ⟪F.g x,F.g z⟫ := by
  have h := J.face H.at_link
  rw [link,inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,H.orthogonal,
    J.orthogonal,H.active.1] at h
  apply le_of_mul_le_mul_left _ (mul_pos κ.npos (rho_pos κ (starZ κ)))
  linarith only [h,congrArg (fun t => t*⟪F.g x,F.g z⟫) (tight_slope κ)]

theorem rigidity (J : Tight κ F y z) : F.g z=κ.Q • F.g x := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  refine (sq_le_sq₀ (norm_nonneg _) (le_refl (0:ℝ))).mp ?_
  rw [zero_pow (by decide : (2:ℕ)≠0)]
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    real_inner_comm,J.active.1,H.active.1]
  linarith only [mul_le_mul_of_nonneg_left (H.inner_third J) κ.Qpos.le]
end Tight

#print axioms Tight.rigidity
end PL01.Family
