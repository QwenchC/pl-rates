import Papers.TurnFrame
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

include O T
lemma fixed_read (hy : y=x-h • V) :
    V=F.g x-(e/r) • F.g y := by
  have hv := T.read
  rw [up,hy] at hv
  apply smul_right_injective E O.pos.ne'
  change h • V=h • (F.g x-(e/r) • F.g y)
  rw [smul_sub,smul_smul,show h*(e/r)=1-b by
    rw [← mul_div_assoc,← O.pay,mul_div_cancel_right₀ _ O.C.rpos.ne'],hy]
  rw [show h • F.g x=x-(x-h • F.g x) by abel,← hv]
  abel

include P
lemma forward_ray (hy : y=x-h • V)
    (he : M O.C.z*w=‖G.g (up F (1-b) x)‖) :
    b • V=(O.σ*(M O.C.z*w)) • O.hor P.frame 1 := by
  rw [O.fixed_read T hy,← O.split_axis P he,grad_up T,grad_up T]
  module

lemma exact_inner (hy : y=x-h • V) :
    ⟪F.g y,V⟫=0 ∧ ⟪F.g x,V⟫=‖V‖^2 := by
  obtain ⟨w,hw,he⟩ := P.exists_scale
  have ho := O.dot_axis P he
  rw [grad_up T,grad_up T,smul_comm (e/r),← smul_sub,← O.fixed_read T hy,
    real_inner_smul_left,real_inner_smul_right] at ho
  have hu := (mul_eq_zero.mp ((mul_eq_zero.mp ho).resolve_left O.L.pos.ne')).resolve_left O.L.pos.ne'
  refine ⟨hu,?_⟩
  have h0 := real_inner_self_eq_norm_sq V
  nth_rw 1 [O.fixed_read T hy] at h0
  rwa [inner_sub_left,real_inner_smul_left,hu,mul_zero,sub_zero] at h0

lemma nearest_bound (U : Strong F κ.lower) (hy : y=x-h • V) (hh : F.f y<F.f x)
    (ht : |t|≤h) (hp : F.f (x-t • V) ≤ F.f y) : t=h := by
  have ho := O.exact_inner T P hy
  by_contra hne
  rcases le_or_gt 0 t with ht'|ht'
  · have hx : ⟪F.g y,x-y⟫=0 := by rw [hy,sub_sub_cancel,real_inner_smul_right,← hy,ho.1,mul_zero]
    have h1 := O.pos
    have h2 : t<h := lt_of_le_of_ne ((le_abs_self _).trans ht) hne
    have hu := div_pos (sub_pos.mpr h2) h1
    have hv := fixed_interior U hx (actual_gap O.L T P hx)
      ⟨hu.le,(div_le_iff₀ h1).mpr (by linarith only [ht'])⟩
    rw [show y+((h-t)/h) • (x-y)=x-t • V by
      rw [hy,sub_sub_cancel,smul_smul,div_mul_cancel₀ _ h1.ne'];module] at hv
    exact (sub_pos.mp ((mul_pos (sq_pos_of_pos hu) (sub_pos.mpr hh)).trans_le hv)).not_ge hp
  have hl := (abs_le.mp (F.quadratic x ((-t) • V))).1
  rw [neg_smul,← sub_eq_add_neg,inner_neg_right,real_inner_smul_right,
    ho.2,norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hl
  have hb : 0 < 2+t := by linarith only [(abs_le.mp ht).1,O.earlier]
  linarith only [mul_nonneg (mul_pos (neg_pos.mpr ht') hb).le (sq_nonneg ‖V‖),hh,hl,hp]

end Orbit

end Relative.ScalePath
end PL01.Family
