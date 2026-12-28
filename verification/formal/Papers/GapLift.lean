import Papers.RestoreCap
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Search
variable {p ℓ e h t r a b z d q u v w η α : ℝ} {κ κ' : Param} {I : Set ℝ}
  {F G G₁ : Smooth E} {x y y₂ V : E} {N : ℕ} {X : ℕ → E}

open ScalePath Saturated Choice

lemma touching (P : Peak κ z F x y) :
    2*F.f x-‖F.g x‖^2+2*⟪F.g x,Displacement F x y⟫-κ.m*‖Displacement F x y‖^2 =
      2*F.f y-‖F.g y‖^2 := by
  have h := P.active.2
  rw [slack,excess,show x-(y-F.g y)=F.g x-Displacement F x y by unfold Displacement;abel,
    sub_sub_cancel,norm_sub_sq_real,Param.n] at h
  rw [P.hit,P.active.1]
  linarith only [h]

lemma cap_next (P : Peak κ z F x y) : Choice.Cap κ F x (Displacement F x y) 0 := by
  rw [Choice.Cap,add_zero,touching P,center,Displacement,add_sub_cancel]
  exact upper_quad _ _

variable (L : Link κ κ' b) (T : Transfer F G (1-b) p ℓ h x y)
include T

include L
lemma actual_gap (P : Peak κ' z G (up F (1-b) x) (up F (1-b) y))
    (hm : ⟪F.g y,x-y⟫=0) :
    2*(F.f x-F.f y)=‖x-y‖^2-κ.n*‖Displacement F x y‖^2 := by
  have h := touching P
  rw [fee_up T,fee_up T,grad_up T,Displacement,center_up T,center_up T,real_inner_smul_left,L.m] at h
  have hh : 2*F.f x-‖F.g x‖^2+2*⟪F.g x,Displacement F x y⟫-κ.m*‖Displacement F x y‖^2 =
      2*F.f y-‖F.g y‖^2 := by
    apply mul_left_cancel₀ L.pos.ne'
    unfold Displacement
    linarith only [h]
  have hi : F.g x-Displacement F x y=F.g y+(x-y) := by unfold Displacement;abel
  have hv := congrArg (fun v => ‖v‖^2) hi
  rw [norm_sub_sq_real,norm_add_sq_real,hm] at hv
  rw [Param.n]
  linarith only [hh,hv]

end Relative.Search
end PL01.Family
