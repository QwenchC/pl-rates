import Papers.ModeStraight
import Papers.ModeRadius
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A : Split E} {p ℓ β r : ℝ} {x y z : E}

namespace Split
def cost (A : Split E) (x : E) (r : ℝ) := sInf (A.ProxCost r x '' A.D)
variable (T : A.Update β x y) (H : A.Data p ℓ)
include T

lemma prior (h : β≤r) (hz : z∈A.D) :
    A.ProxCost β x y ≤ A.ProxCost r x z := by
  apply le_trans (T.2.2 hz)
  rw [ProxCost,ProxCost]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right h zero_le_two) (sq_nonneg _))

lemma bdd (h : β≤r) : BddBelow (A.ProxCost r x '' A.D) := by
  refine ⟨A.ProxCost β x y,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact prior T h hv

lemma cost_le (h : β≤r) (hz : z∈A.D) : A.cost x r≤A.ProxCost r x z :=
  csInf_le (bdd T h) (mem_image_of_mem _ hz)
include H
lemma midpoint (hr : β≤r) {u : E} (hu : u∈A.D) (hz : z∈A.D) :
    2*A.cost x r+r/4*‖z-u‖^2≤A.ProxCost r x u+A.ProxCost r x z := by
  let c := (1/2:ℝ)
  have h0 : 0≤c := by norm_num [c]
  have h1 : c+c=1 := by norm_num [c]
  let s := c • u+c • z
  have h := cost_le T hr (H.cvx.1 hu hz h0 h0 h1)
  have hh := H.cvx.2 hu hz h0 h0 h1
  have e : 2*‖s-x‖^2+‖z-u‖^2/2 = ‖u-x‖^2+‖z-x‖^2 := by
    rw [show s-x = c • ((u-x)+(z-x)) by unfold s c;module,
      show z-u=z-x-(u-x) by abel,norm_smul,Real.norm_eq_abs,abs_of_nonneg h0,
      mul_pow,norm_add_sq_real,norm_sub_sq_real (z-x) (u-x),real_inner_comm (z-x) (u-x)]
    unfold c
    ring
  have v : 2*⟪A.f.g x,s-x⟫=⟪A.f.g x,u-x⟫+⟪A.f.g x,z-x⟫ := by
    rw [show s-x=c • ((u-x)+(z-x)) by unfold s c;module,
      real_inner_smul_right,inner_add_right]
    unfold c
    ring
  change A.cost x r ≤ A.ProxCost r x s at h
  change A.r s≤c*A.r u+c*A.r z at hh
  unfold ProxCost at h ⊢
  unfold c at hh
  linarith only [h,hh,v,congrArg (r*·) e]

end Split
end PL01.Family.PG
