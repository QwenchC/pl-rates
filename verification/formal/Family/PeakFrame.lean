import Family.Energy
/-! Aligning the entire critical arc with observations by its endpoint angle. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {κ : Param}

variable {g : E} {w τ c b₀ S ε d r η : ℝ}
variable [CompleteSpace E] {F : Smooth E} {x y : E}

variable {z : ℝ}

lemma Pattern.sin_sum (C : Pattern κ d r) : 0 < sin C.sumAng :=
  Real.sin_pos_of_pos_of_lt_pi
    (add_pos_of_pos_of_nonneg C.angle_pos (arctan_nonneg.mpr C.base))
    (by unfold sumAng; linarith only [C.angle',arctan_lt_pi_div_two C.z])

omit [CompleteSpace E] in
lemma rotate_norm {G U : E} {θ : ℝ} (hr : 0 < r) (hθ : 0 < sin θ)
    (hU : ‖U‖^2=r^2*‖G‖^2) (h : ⟪U,G⟫=r*cos θ*‖G‖^2) :
    ‖(r*cos θ) • G-U‖ = r*sin θ*‖G‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,
    real_inner_comm,hU,h]
  linear_combination -(r^2*‖G‖^2)*sin_sq_add_cos_sq θ

namespace Peak
variable (H : Peak κ z F x y)
include H

def arc := canonical κ H.interior.le

def frame : Axes E where
  e := ‖F.g x‖⁻¹ • F.g x
  u := (rho κ z*sin H.arc.sumAng*‖F.g x‖)⁻¹ •
    ((rho κ z*cos H.arc.sumAng) • F.g x-F.g y)
  en := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr H.pos_grad),inv_mul_cancel₀ H.pos_grad.ne']
  un := by
    have hi := mul_pos (mul_pos (rho_pos κ z) H.arc.sin_sum) H.pos_grad
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hi),
      rotate_norm (rho_pos κ z) H.arc.sin_sum H.active.1 H.angle,inv_mul_cancel₀ hi.ne']
  eu := by
    rw [real_inner_smul_left,real_inner_smul_right,inner_sub_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,real_inner_comm,H.angle]
    simp only [arc,sub_self,mul_zero]

lemma exists_scale : ∃ w > 0, M z*w=‖F.g x‖ :=
  ⟨_,div_pos H.pos_grad (Mpos _),mul_div_cancel₀ _ (Mpos _).ne'⟩

lemma aligned (he : M z*w=‖F.g x‖) :
    H.arc.g H.frame w=F.g x := by
  change (M z*w) • ‖F.g x‖⁻¹ • F.g x = _
  rw [he,smul_smul,mul_inv_cancel₀ H.pos_grad.ne',one_smul]

lemma at_end (he : M z*w=‖F.g x‖) :
    H.arc.g (H.arc.nextAxes H.frame) (rho κ z*w)=F.g y := by
  have hi := mul_pos (mul_pos (rho_pos κ z) H.arc.sin_sum) H.pos_grad
  have h1 : ‖F.g x‖ • H.frame.e=F.g x := by
    change ‖F.g x‖ • ‖F.g x‖⁻¹ • F.g x=_
    rw [smul_smul,mul_inv_cancel₀ H.pos_grad.ne',one_smul]
  have h2 : (rho κ z*sin H.arc.sumAng*‖F.g x‖) • H.frame.u=
      (rho κ z*cos H.arc.sumAng) • F.g x-F.g y := by
    unfold frame
    dsimp only
    rw [smul_smul,mul_inv_cancel₀ hi.ne',one_smul]
  rw [Pattern.g,Pattern.nextAxes,Axes.flip]
  dsimp only
  rw [Axes.T,show M H.arc.z*(rho κ z*w)=rho κ z*‖F.g x‖ by
    change M z*(rho κ z*w)=_
    rw [← he];ring]
  linear_combination (norm := module) (rho κ z*cos H.arc.sumAng) • h1 - h2

lemma termination (hw : 0 < w) (he : M z*w=‖F.g x‖) :
    H.arc.Z H.frame w (H.arc.time w) = -(critical κ z • F.g x)-F.g y := by
  have h : H.arc.Z H.frame w (H.arc.time w) + critical κ z • H.arc.g H.frame w =
      -H.arc.g (H.arc.nextAxes H.frame) (rho κ z*w) := by
    have hp : H.arc.P=rho κ z := rfl
    rw [H.arc.Z_end H.frame hw,hp,Pattern.T,Pattern.N,H.arc.ang_end hw,H.arc.next_g]
    module
  rw [H.aligned he,H.at_end he] at h
  rw [eq_sub_of_add_eq h]
  abel

lemma value (he : M z*w=‖F.g x‖) :
    2*κ.a*F.f x=w^2+κ.a*‖F.g x‖^2 := by
  have h := H.gradient_energy
  have eq : ‖F.g x‖^2=(1+z^2)*w^2 := by rw [← he,mul_pow,Msq]
  have ha := κ.ha
  have hm : 0 < 1+z^2 := by positivity
  unfold energyAt at h
  field_simp at h
  apply mul_left_cancel₀ hm.ne'
  linear_combination eq - h

end Peak

#print axioms Peak.termination
end PL01.Family
