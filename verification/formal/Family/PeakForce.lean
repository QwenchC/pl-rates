import Family.PeakSweep
/-! Two equalities at any strictly interior critical step force every other gradient. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}
variable [CompleteSpace E] {F : Smooth E} {x y : E}

namespace Peak
variable {z : ℝ} (H : Peak κ z F x y)
include H

lemma slope :
    k κ (critical κ z)*(cos H.arc.sumAng+z*sin H.arc.sumAng)=κ.n*rho κ z := by
  let C := H.arc
  have h : M z*cos (PL01.Family.angle κ C.z C.v) = cos C.sumAng+z*sin C.sumAng := by
    have he : C.sumAng-arctan z=PL01.Family.angle κ C.z C.v := add_sub_cancel_right _ _
    rw [← he,cos_sub,cos_arctan,sin_arctan]
    change M z*(cos C.sumAng*(1/M z)+sin C.sumAng*(z/M z))=_
    have := Mpos z
    field_simp
  change k κ (critical κ z)*(cos C.sumAng+z*sin C.sumAng)=_
  rw [← h,k,← mul_assoc]
  have h1 := C.coord₁
  change (1+κ.m*critical κ z)*M z*cos (PL01.Family.angle κ C.z C.v) = rho κ z-κ.m*rho κ z at h1
  rw [h1,Param.n]
  ring

variable {u : E}

lemma inner_third (J : Peak κ z F y u) :
    (rho κ z)^2*‖F.g x‖^2 ≤ ⟪F.g x,F.g u⟫ := by
  have h := J.face H.at_link
  rw [link,inner_sub_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    real_inner_comm (F.g y) (F.g x),H.angle,real_inner_comm (F.g u) (F.g y),J.angle,H.active.1] at h
  have hk : 0 < k κ (critical κ z) := by rw [k,critical_eq];exact critK_pos _ _
  apply le_of_mul_le_mul_left _ (mul_pos H.interior hk)
  have hp := H.slope
  have ht := sin_sq_add_cos_sq H.arc.sumAng
  unfold arc at h hp ht
  linarith only [h,congrArg (fun t => t*((rho κ z)^2*‖F.g x‖^2*sin (canonical κ H.interior.le).sumAng)) hp,
    congrArg (fun t => t*(z*k κ (critical κ z)*(rho κ z)^2*‖F.g x‖^2)) ht]

theorem rigidity (J : Peak κ z F y u) : F.g u=(rho κ z)^2 • F.g x := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  refine (sq_le_sq₀ (norm_nonneg _) (le_refl (0:ℝ))).mp ?_
  rw [zero_pow (by decide : (2:ℕ)≠0)]
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    real_inner_comm,J.active.1,H.active.1]
  linarith only [mul_le_mul_of_nonneg_left (H.inner_third J) (sq_nonneg (rho κ z))]

end Peak
#print axioms Peak.rigidity
end PL01.Family
