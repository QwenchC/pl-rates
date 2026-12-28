import Papers.MixSlope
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

open Choice
include T P J
variable (U : Strong F κ.lower)
include U
lemma eventually_lower {β : ℝ} (hb : β < 0)
    (hs : O.costB+κ.n*β^2-κ.m*(O.alt β)^2 < 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), F.f (y+s • O.alt β • (O.pivot P.frame).e) < F.f y := by
  obtain ⟨w,hw,he⟩ := P.exists_scale
  let a := (d+e*r)*(r*(M O.C.z*w))
  have ha : 0<a := mul_pos O.α_pos (mul_pos O.C.rpos (mul_pos (Mpos _) hw))
  have h1 := (O.limiting P.frame w β a hw).eventually (gt_mem_nhds hs)
  have h2 : ∀ᶠ s in 𝓝[>] (0:ℝ), (1-β)/a*s ∈ Icc (0:ℝ) 1 := by
    have h0 : Tendsto (fun s => (1-β)/a*s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (show ContinuousWithinAt (fun s => (1-β)/a*s) (Ioi 0) 0 by fun_prop).tendsto
    filter_upwards [self_mem_nhdsWithin,h0.eventually (gt_mem_nhds zero_lt_one)] with s (h : 0 < s) hs'
    exact ⟨mul_nonneg (div_nonneg (by linarith only [hb]) ha.le) h.le, le_of_lt hs'⟩
  filter_upwards [h1,h2,O.back_eventually hw,self_mem_nhdsWithin] with s hu ht hh (h : 0 < s)
  have h3 := Choice.Cap.combine U (O.cap_past T P hw he hh) (O.cap_future T P J he) ht
  rw [O.mixEq P.frame w β a ha h,O.mixHeight P.frame w β a h] at h3
  have h4 := h3.project (C:=s • O.alt β • (O.pivot P.frame).e)
    (by
      apply mul_left_cancel₀ O.L.pos.ne'
      rw [mul_zero,← real_inner_smul_left,← grad_up T,O.end_axis P he]
      change ⟪_ • O.ver P.frame 1,s • O.alt β • O.hor P.frame 1⟫=0
      rw [real_inner_comm,real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,O.hv]
      ring)
  rw [← smul_sub,norm_smul,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs] at h4
  change O.mixL P.frame w β a s+‖O.alt β • (O.pivot P.frame).e-O.mixV P.frame w β a s‖^2-
      κ.m*‖O.mixV P.frame w β a s‖^2 < 0 at hu
  linarith only [h4,mul_neg_of_pos_of_neg (pow_pos h 2) hu]


theorem escape (hy : y=x-h • V) (hi : 1<O.Xi) :
    ∃ t, h<t ∧ F.f (x-t • V)<F.f y := by
  let β := obstruction κ.n O.c O.C.z O.costB
  have hu := O.chord.trans O.wide
  have hb : β<0 := obstruction_neg κ.npos O.cpos hu O.cost_pos
  obtain ⟨s,hs,ht⟩ := (eventually_mem_nhdsWithin.and (O.eventually_lower T P J U hb
    (Choice.witness κ.npos hu O.cost_pos hi))).exists
  have hs' : 0<s := hs
  have ha : O.alt β<0 :=
    sub_neg.mpr ((mul_neg_of_pos_of_neg O.cpos hb).trans (sub_pos.mpr hu))
  obtain ⟨w,hw,he⟩ := P.exists_scale
  let m := O.σ*(M O.C.z*w)
  have hm : 0 < m := mul_pos O.spos (mul_pos (Mpos _) hw)
  let t := s*O.alt β*b/m
  have hn : t<0 := div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs' ha) O.L.pos) hm
  refine ⟨h-t,by linarith only [hn],?_⟩
  have hv : (O.pivot P.frame).e=(b/m) • V := by
    change O.hor P.frame 1=_
    apply smul_right_injective E hm.ne'
    change m • O.hor P.frame 1=m • (b/m) • V
    rw [smul_smul,mul_div_cancel₀ _ hm.ne']
    exact (O.forward_ray T P hy he).symm
  rw [show x-(h-t) • V=y+s • O.alt β • (O.pivot P.frame).e by
    rw [hv,hy];unfold t; module]
  exact ht

end Orbit

end Relative.ScalePath
end PL01.Family
