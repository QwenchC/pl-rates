import Papers.LiftPair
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

variable (L : Link κ κ' b) (T : Transfer F G (1-b) p ℓ h x y)
include T

lemma upper_back (hb : 0<b) (hb' : b≤1) {A : E}
    (B : TopQuad G A (b*q)) : TopQuad F A q := by
  intro z
  rcases hb'.eq_or_lt with h1|h1
  · subst b
    have hv := T.val z
    simp only [sub_self,sub_zero,up,zero_smul,zero_div,zero_mul,one_mul] at hv
    simpa only [one_mul,hv] using B z
  have ha := sub_pos.mpr h1
  obtain ⟨J⟩ := Inverse.exists_inv F ha (sub_lt_self _ hb)
  let s := b • z+(1-b) • A
  have hu : up F (1-b) (J.P s)=s := sub_eq_iff_eq_add.mpr (J.eqn s)
  have hs : G.f s=b*J.f s := by
    have ht := T.val (J.P s)
    rw [hu,sub_sub_cancel] at ht
    exact ht
  have hh := B s
  rw [hs,show s-A=b • (z-A) by unfold s;module,norm_smul,Real.norm_eq_abs,abs_of_pos hb,mul_pow] at hh
  have hi := J.upper s z
  rw [show z-s=(1-b) • (z-A) by unfold s;module,norm_smul,Real.norm_eq_abs,abs_of_pos ha,
    show ((1-b)*‖z-A‖)^2/(2*(1-b))=(1-b)*‖z-A‖^2/2 by field_simp] at hi
  apply le_of_mul_le_mul_left _ hb
  linarith only [hh,mul_le_mul_of_nonneg_left hi hb.le]

lemma grad_up (z : E) : G.g (up F (1-b) z)=b • F.g z := by rw [T.grad,sub_sub_cancel]
lemma fee_up (z : E) :
    2*G.f (up F (1-b) z)-‖G.g (up F (1-b) z)‖^2=b*(2*F.f z-‖F.g z‖^2) := by
  rw [T.val,grad_up T,sub_sub_cancel,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

include L
lemma restore_cap (hb : b≤1) {A : E} (z : E)
    (C : Choice.Cap κ' G (up F (1-b) z) A (b*q)) : Choice.Cap κ F z A q := by
  apply upper_back T L.pos hb
  unfold Choice.Cap at C
  rw [fee_up T,center,grad_up T,show up F (1-b) z-b • F.g z=z-F.g z by unfold up;module,
    real_inner_smul_left,L.m] at C
  unfold center
  convert C using 1
  ring

def Displacement (F : Smooth E) (x y : E) := (y-F.g y)-(x-F.g x)

omit L in
lemma center_up (z : E) : up F (1-b) z-G.g (up F (1-b) z)=z-F.g z := by
  rw [grad_up T,up];module

end Relative.Search
end PL01.Family
