import Papers.ActionModel
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Action
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {p ℓ β l u r h t s a b K U M C ε : ℝ} {x y z g d G : E}

namespace Model
variable (B : Model E p ℓ β)

lemma semiconvex (hg : B.sub z g) (hx : x∈B.D) :
    B.F z+⟪g,x-z⟫+ℓ/2*‖x-z‖^2≤B.F x := by
  have h := hg _ (show B.orig+x∈B.obj.D from hx)
  have h1 := B.data.low (B.orig+z) (B.orig+x)
  rw [add_sub_add_left_eq_sub,inner_sub_left] at h
  rw [add_sub_add_left_eq_sub] at h1
  unfold F Split.F
  linarith only [h,h1]

lemma lower (hx : x∈B.D) : B.F 0+⟪B.g0,x⟫+ℓ/2*‖x‖^2≤B.F x := by
  simpa using B.semiconvex B.sub0 hx

lemma mono (hg : B.sub z g) (hz : z∈B.D) : ℓ*‖z‖^2+⟪B.g0,z⟫≤⟪g,z⟫ := by
  have h := B.semiconvex hg B.anchor
  rw [zero_sub,inner_neg_right,norm_neg] at h
  linarith only [h,B.lower hz]

lemma strong_lower (hx : x∈B.D) :
    B.F 0+⟪B.g0,x⟫+‖x‖^2/2-(1-ℓ)*psi B.sec x≤B.F x := by
  have h := B.move.sub B.data.cvx _ (show B.orig+x∈B.obj.D from hx)
  rw [add_sub_cancel_left] at h
  rw [B.at_zero,B.e0,inner_add_left,psi]
  unfold F Split.F jump
  linarith only [B.f x,h]

lemma support (hg : B.sub z g) :
    B.F z-B.F 0+load B.sec ℓ z≤⟪g,z⟫ := by
  have h := hg _ B.move.2.1
  rw [show B.orig-(B.orig+z)= -z by abel,inner_neg_right,inner_sub_left] at h
  have e := congrArg (fun v : E => ⟪v,z⟫) (B.grad z)
  simp only [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at e
  rw [B.at_zero,load,psi,Q,inner_sub_left,real_inner_self_eq_norm_sq]
  unfold F Split.F
  linarith only [h,B.f z,e]

lemma radial (hr : r∈Icc (0:ℝ) 1) :
    B.F (r • B.jump)-B.F 0 + r*(1-r)/2*‖B.jump‖^2 -
      (1-ℓ)*(r*psi B.sec B.jump-psi B.sec (r • B.jump)) ≤
    r*(B.F B.jump-B.F 0) := by
  have hh := B.data.cvx.2 B.move.1 B.move.2.1 hr.1 (sub_nonneg.mpr hr.2) (add_sub_cancel _ _)
  rw [show r • B.init+(1-r) • B.orig=B.orig+r • B.jump by unfold jump;module,
    smul_eq_mul,smul_eq_mul] at hh
  have h1 := B.f B.jump
  rw [show B.orig+B.jump=B.init by unfold jump;abel] at h1
  have h2 := B.f (r • B.jump)
  rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1] at h2
  rw [B.at_zero,B.at_jump,psi,psi,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
  unfold F Split.F
  linarith only [hh,h2,congrArg (r*·) h1]
end Model
end PL01.Family.PG.Action
