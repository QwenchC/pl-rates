import Papers.LensAngles
/-! Both directions of the angle inequality, including collinear data. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}
open InnerProductGeometry
variable {w g : E}

namespace Ends
variable (H : Ends a l d T s w g)
include H

lemma need (h : Fits a l d T w g) :
    InnerProductGeometry.angle g w ≤ turn a l d T s ‖w‖ ‖g‖ := by
  let A := InnerProductGeometry.angle g w
  let V := terminalDirection a l d T ‖g‖
  let B := arccos (bar a l d s/‖w‖)
  let W := ‖w‖ • ray (V-A)
  have hx : Fits a l d T W (wall a l d T) := by
    apply transport _ _ _ h
    · rw [H.phi,norm_smul,nr,Real.norm_eq_abs,abs_norm,mul_one]
    · simp [W,norm_smul,nr]
    rw [H.phi,← cos_angle_mul_norm_mul_norm]
    unfold W V A
    rw [real_inner_smul_left,real_inner_smul_right,ray_dot,sub_right_comm,
      sub_self,zero_sub,cos_neg]
    exact le_of_eq (by ring)
  have hw := H.front hx H.hs
  have he : ⟪aim a l d s,tangent a l d s 0⟫=(a-l)*s := by
    rw [tangent,aim,proj];ring
  rw [← he,H.chi] at hw
  unfold aim W at hw
  rw [real_inner_smul_right,real_inner_smul_right,side_dot,side_dot,add_sub_cancel_right] at hw
  have hi := le_of_mul_le_mul_left hw H.nw
  have h1 := H.reduced
  change V-phase a l d s ∈ Icc (0:ℝ) (π/2) at h1
  have h2 : B ≤ π/2 := arccos_le_pi_div_two.mpr (div_nonneg (sqrt_nonneg _) H.nw.le)
  have h3 : B ∈ Icc (-(π/2)) (π/2) :=
    ⟨(neg_nonpos.mpr (by positivity)).trans (arccos_nonneg _),h2⟩
  have h4 : 0 ≤ A := angle_nonneg _ _
  have h5 : A < π/2 := H.half
  have h6 : V-A-phase a l d s ∈ Icc (-(π/2)) (π/2) := by
    constructor <;> linarith [h1.1,h1.2]
  have hb := (strictMonoOn_sin.le_iff_le h3 h6).mp hi
  rw [← same]
  change A ≤ V-phase a l d s-B
  linarith

lemma enough (h : InnerProductGeometry.angle g w ≤ turn a l d T s ‖w‖ ‖g‖) :
    Fits a l d T w g := by
  have hx : Fits a l d T (tangent a l d s 0) (wall a l d T) :=
    ⟨_,H.run (Ico_subset_Icc_self H.hs)⟩
  apply transport _ _ _ hx
  · simp [H.phi,norm_smul,nr]
  · simp [H.chi,norm_smul,nr]
  rw [H.phi,H.chi,real_inner_smul_left,real_inner_smul_right,ray_dot,
    ← cos_angle_mul_norm_mul_norm]
  have he := H.reduced
  rw [← same] at h
  rw [show arccos (bar a l d s/‖w‖)+phase a l d s-terminalDirection a l d T ‖g‖ =
    -(terminalDirection a l d T ‖g‖-phase a l d s-arccos (bar a l d s/‖w‖)) by ring,cos_neg]
  have hp := cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _)
    (by linarith [he.2,arccos_nonneg (bar a l d s/‖w‖),pi_pos]) h
  linarith only [mul_le_mul_of_nonneg_left hp (mul_pos H.ng H.nw).le]

theorem sharp :
    Fits a l d T w g ↔ InnerProductGeometry.angle g w ≤ turn a l d T s ‖w‖ ‖g‖ :=
  ⟨H.need,H.enough⟩

end Ends

end Interp.Anchor
end PL01.Family
