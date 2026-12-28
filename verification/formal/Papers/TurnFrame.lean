import Papers.TightFee
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param}

variable {κ' : Param} {x y : E} {u₀ u₁ : E × ℝ}

namespace Orbit
variable (O : Orbit κ κ' b d r h e) (D : Axes E)
variable [CompleteSpace E] {F G : Smooth E} {x y y₂ V : E}

def core := canonical κ' O.hz.le

def pivot : Axes E where
  e := O.hor D 1
  u := -O.ver D 1
  en := O.horN D 1
  un := by rw [norm_neg,O.verN]
  eu := by rw [inner_neg_right,O.hv,neg_zero]

lemma turn_core : O.core.sumAng=O.C.sumAng := by
  change Family.angle κ' O.C.z (root κ' O.C.z)+arctan O.C.z=_
  rw [← O.end_param];rfl

variable (P : Peak κ' O.C.z G x y)

lemma origin_axis (he : M O.C.z*w=‖G.g x‖) :
    G.g x=(M O.C.z*w) • O.ver P.frame 0 := (P.aligned he).symm

lemma end_axis (he : M O.C.z*w=‖G.g x‖) :
    G.g y=(r*(M O.C.z*w)) • O.ver P.frame 1 := by
  have hv := (P.at_end he).symm
  change G.g y=(M O.C.z*(rho κ' O.C.z*w)) • (P.frame.flip O.core.sumAng).e at hv
  rw [turn_core,← O.rate,mul_left_comm] at hv
  exact hv

lemma old_axis (he : M O.C.z*w=‖G.g x‖) :
    G.g x=(M O.C.z*w) • (e • O.ver P.frame 1+O.σ • O.hor P.frame 1) := by
  rw [O.origin_axis P he,O.invV P.frame 0]

lemma split_axis (he : M O.C.z*w=‖G.g x‖) :
    G.g x-(e/r) • G.g y=(O.σ*(M O.C.z*w)) • O.hor P.frame 1 := by
  rw [O.old_axis P he,O.end_axis P he,smul_smul,
    show e/r*(r*(M O.C.z*w))=e*(M O.C.z*w) by field_simp [O.C.rpos.ne']]
  module

include P in
lemma dot_axis (he : M O.C.z*w=‖G.g x‖) :
    ⟪G.g y,G.g x-(e/r) • G.g y⟫=0 := by
  rw [O.split_axis P he,O.end_axis P he,real_inner_comm,real_inner_smul_right,
    real_inner_smul_left,O.hv,mul_zero,mul_zero]


end Orbit

end Relative.ScalePath
end PL01.Family
