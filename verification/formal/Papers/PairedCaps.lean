import Papers.FromJoint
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

open Saturated Search
variable (T : Transfer F G (1-b) p ℓ h x y)
    (P : Peak κ' O.C.z G (up F (1-b) x) (up F (1-b) y))

variable (J : Peak κ' O.C.z G (up F (1-b) y) (up F (1-b) y₂))

lemma past_price (he : M O.C.z*w=‖G.g (up F (1-b) x)‖) :
    link κ' (critical κ' O.C.z) (G.g (up F (1-b) x)) (G.g (up F (1-b) y)) =
      (k κ' d*O.σ*(M O.C.z*w)) • O.unitLink P.frame := by
  rw [link,← O.duration,O.old_axis P he,O.end_axis P he,unitLink,pivot]
  dsimp only
  rw [Param.n]
  match_scalars <;> first | ring1 | linarith only [congrArg (fun t => M O.C.z*w*t) O.eq_a]

include T
lemma cap_past (hw : 0<w) (he : M O.C.z*w=‖G.g (up F (1-b) x)‖)
    (hs : O.backTime w s ∈ Ioc (0:ℝ) (O.core.time w)) :
    Choice.Cap κ F y (O.past P.frame w s)
      (2*(k κ' d*O.σ*(M O.C.z*w)/b)*⟪O.unitLink P.frame,O.past P.frame w s⟫) := by
  have hh := P.fromArc hw he hs
  dsimp only at hh
  rw [O.past_price P he,real_inner_smul_left] at hh
  apply restore_cap O.L T O.le
  have hv : O.past P.frame w s=P.arc.Z P.frame w (O.backTime w s)-
      (-(critical κ' O.C.z • G.g (up F (1-b) x))-G.g (up F (1-b) y)) := by
    rw [← P.termination hw he];rfl
  rw [show b*(2*(k κ' d*O.σ*(M O.C.z*w)/b)*⟪O.unitLink P.frame,O.past P.frame w s⟫)=
      2*(k κ' d*O.σ*(M O.C.z*w)*⟪O.unitLink P.frame,O.past P.frame w s⟫)
      by field_simp [O.L.pos.ne'],hv]
  exact hh

include J
lemma cap_future (he : M O.C.z*w=‖G.g (up F (1-b) x)‖) :
    Choice.Cap κ F y
      (((d+e*r)*(r*(M O.C.z*w))) • ((O.pivot P.frame).u-O.c • (O.pivot P.frame).e)) 0 := by
  have hp := cap_next J
  have ht : Displacement G (up F (1-b) y) (up F (1-b) y₂) =
      ((d+e*r)*(r*(M O.C.z*w))) • ((O.pivot P.frame).u-O.c • (O.pivot P.frame).e) := by
    rw [Displacement,P.rigidity J,← O.rate,J.move,PL01.step,← O.duration,
      O.old_axis P he,O.end_axis P he]
    rw [smul_sub _ (O.pivot P.frame).u,smul_smul _ O.c,
      show (d+e*r)*(r*(M O.C.z*w))*O.c=r*(M O.C.z*w)*(r*O.σ) by
        rw [c]; field_simp [O.α_pos.ne']]
    simp only [pivot]
    module
  apply restore_cap O.L T O.le
  rw [mul_zero,← ht]
  exact hp

end Orbit

end Relative.ScalePath
end PL01.Family
