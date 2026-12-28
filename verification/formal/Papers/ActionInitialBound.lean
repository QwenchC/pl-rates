import Papers.ActionInitial
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β : ℝ} {x y z : E}
variable {K L α c w a b m δ J M d ρ r T e g ξ j df : ℝ} {X Y P Z : E} {U : State}

namespace Radial
namespace Initial
variable (L0 : Initial ℓ β K L α c w J M U)
variable (B : Model E p ℓ β)
include L0

lemma evaluate (P Z : E) (df : ℝ) :
    B.value U (c • P) df (debit0 (1-β) (β-ℓ) L w B.X B.Y P) Z =
    core (1-β) (β-ℓ) K α J M (1-ℓ) (M*U.r) df w (psi B.sec Z) B.X B.Y P Z := by
  have hx : U.H*U.r*c^2=(K*(1-β)-(J+M)*α)*α := by
    rw [← L0.start,show U.H*U.r*c^2=U.H*c*(U.r*c) by ring,L0.first]
  have hy : (1-ℓ)*U.T*c= -M*α^2 := by
    rw [L0.dT]
    linear_combination -α*c*L0.dG-M*α*L0.first
  simp only [Model.value,Model.extra,Model.base,core,L0.scale,L0.dI,L0.dJ,L0.second,
    L0.main,L0.comp,L0.fee,real_inner_smul_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos L0.cpos]
  linear_combination (‖P‖^2/2)*hx + (-⟪P,Z⟫-α*⟪P,B.Y⟫)*L0.start +
    ⟪P,B.Y⟫*hy - df*L0.dG

lemma paid (h : B.SplitEdge (c • P) df) (Z : E) :
    0≤ M*U.r*df-M*psi B.sec Z-M*(‖Q B.sec Z‖^2/2)+M*⟪Q B.sec Z,Z⟫-M*α*⟪Q B.sec Z,P⟫ := by
  have h1 := mul_nonneg (mul_nonneg L0.mn L0.rpos.le) (h.valid Z)
  have h2 := mul_nonneg (mul_nonneg L0.mn (sub_nonneg.mpr L0.rle)) (B.end_nn Z)
  rw [Model.outward,real_inner_smul_right] at h1
  rw [Model.outward,inner_zero_right] at h2
  linear_combination h1+h2-M*⟪Q B.sec Z,P⟫*L0.first

lemma start_bound (h : B.SplitEdge (c • P) df) (hz : Z∈B.D) :
    B.value U (c • P) df (debit0 (1-β) (β-ℓ) L w B.X B.Y P) Z ≤ K*(B.F Z-B.F 0) := by
  rw [L0.evaluate]
  have h1 := B.strong_lower hz
  rw [B.slope,inner_add_left,real_inner_smul_left,real_inner_smul_left] at h1
  have h2 := initial_identity (1-β) (β-ℓ) K α J M (1-ℓ) (M*U.r) df w
    (psi B.sec Z) B.X B.Y P Z (Q B.sec Z)
  have h3 := mul_nonneg (div_nonneg L0.mn (show 0≤(2:ℝ) by norm_num)) (sq_nonneg ‖Q B.sec Z-Z+α • P‖)
  linarith only [h2,h3,L0.cross (P-B.X) (Z-α • (P-B.Y)),L0.paid B h Z,
    mul_le_mul_of_nonneg_left h1 L0.ak.le]
end Initial
end Radial
end PL01.Family.PG.Action
