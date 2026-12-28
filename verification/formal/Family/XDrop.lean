import Family.XCenter
/-! Lipschitz control and surjectivity of the forward envelope. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

namespace Center
variable (J : Center G α)
def g (x : E) := (1-α)⁻¹ • G.g (J.P x)
def f (x : E) := G.f (J.P x)/(1-α)+α/2*‖J.g x‖^2

lemma value (x : E) : (1-α) • J.g x = G.g (J.P x) := smul_inv_smul₀ J.lag.gap.ne' _
lemma center (x : E) : x-J.P x = α • J.g x := by
  apply smul_right_injective E J.lag.gap.ne'
  dsimp only
  rw [smul_comm (1-α) α,J.value]
  have h := J.eqn x
  calc
    _ = (1-α) • x+α • (J.P x-G.g (J.P x))-J.P x+α • G.g (J.P x) := by module
    _ = _ := by rw [← h,sub_self,zero_add]

lemma fixed {u v : E} (h : v=(1-α) • u+α • (v-G.g v)) : J.P u=v := by
  have hq : J.P u-v=α • (J.P u-G.g (J.P u)-(v-G.g v)) := by
    rw [smul_sub,show α • (v-G.g v)=v-(1-α) • u by rw [eq_sub_iff_add_eq'];exact h.symm,
      show α • (J.P u-G.g (J.P u))=J.P u-(1-α) • u by rw [eq_sub_iff_add_eq'];exact (J.eqn u).symm]
    abel
  have hl : ‖J.P u-v‖ ≤ α*(1-sector α)*‖J.P u-v‖ := by
    conv_lhs => rw [hq,norm_smul,Real.norm_eq_abs,abs_of_pos J.lag.pos]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (forward_lip J.lower (sector_lt J.lag) _ _) J.lag.pos.le
  by_contra hd
  have ht : α*(1-sector α) < 1 := by
    have := J.lag.pos
    unfold sector
    field_simp
    linarith only [J.lag.lt]
  exact (mul_lt_of_lt_one_left (norm_sub_pos_iff.mpr hd) ht).not_ge hl

def pull (y : E) := y+α • ((1-α)⁻¹ • G.g y)

lemma right (y : E) : J.P (pull (α:=α) (G:=G) y)=y := by
  apply J.fixed
  rw [pull,smul_add,smul_comm (1-α) α,smul_inv_smul₀ J.lag.gap.ne']
  module

lemma lip (x y : E) : ‖J.g x-J.g y‖ ≤ ‖x-y‖ := by
  have hα := J.lag.pos
  have hb := J.lag.gap
  let u := J.P x
  let v := J.P y
  let Y := (u-G.g u)-(v-G.g v)
  have h : (1+α)*‖Y‖^2 ≤ 2*⟪Y,u-v⟫ := by
    have h := forward_inner J.lower (sector_lt J.lag) u v
    have he : 1-sector α = 2/(1+α) := by unfold sector;field_simp;ring
    rw [he,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
    rwa [mul_comm]
  have e1 : (1-α) • (J.g x-J.g y)=(u-v)-Y := by
    rw [smul_sub,J.value,J.value]
    unfold Y u v; abel
  have e2 : (1-α) • (x-y)=(u-v)-α • Y := by
    have h1 : (1-α) • x=u-α • (u-G.g u) := eq_sub_iff_add_eq.mpr (J.eqn x).symm
    have h2 : (1-α) • y=v-α • (v-G.g v) := eq_sub_iff_add_eq.mpr (J.eqn y).symm
    rw [smul_sub,h1,h2]; unfold Y; module
  apply le_of_mul_le_mul_left _ hb
  rw [← abs_of_pos hb,← Real.norm_eq_abs,← norm_smul,← norm_smul,e1,e2]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real,norm_sub_sq_real (u-v) (α • Y),norm_smul,Real.norm_eq_abs,abs_of_pos hα,
    real_inner_smul_right,real_inner_comm Y _]
  linarith only [mul_le_mul_of_nonneg_left h hb.le]

end Center
end Relative
end PL01.Family
