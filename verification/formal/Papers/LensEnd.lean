import Papers.LensMotion
/-! No bounded multiplier assumption at the last point. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}

namespace Lens
variable (H : Lens a l d T)
include H

variable {w : R2} {X : ℝ → R2}
lemma cone (h : Rides a l d T w (wall a l d T) X)
    (hs : s ∈ Ico (0:ℝ) T) (ht : t ∈ Ico (0:ℝ) T) (hst : s ≤ t) :
    ⟪price a l d t,X t-wall a l d t⟫ ≤ ⟪price a l d s,X s-wall a l d s⟫ := by
  refine comparison H.hl.le h hs.1 ht.2.le hst (H.cprice ht hs.1) cwall.continuousOn ?_
  intro x hx
  have hx' : x ∈ Ico (0:ℝ) T := ⟨hs.1.trans hx.1,hx.2.trans ht.2⟩
  refine ⟨_,_,H.dprice hx',H.dwall hx',?_⟩
  have hp := H.bp hx'
  have hw := H.on_wall (Ico_subset_Icc_self hx')
  have hi := h.inside x (Ico_subset_Icc_self hx')
  have he : ⟪wall a l d x,X x-wall a l d x⟫ ≤ 0 := by
    have ee := sq_nonneg ‖wall a l d x-X x‖
    rw [norm_sub_sq_real] at ee
    rw [inner_sub_right,real_inner_self_eq_norm_sq]
    linarith
  have hh := mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg H.diff.le (pow_nonneg hp.le 3)) he
  rw [real_inner_smul_left,price,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  simp only [aim,ns] at *
  linarith only [hh]

lemma end_limit (hs : s ∈ Ico (0:ℝ) T) (hp : 0 ≤ p)
    (h : ∀ t ∈ Ioo s T, bar a l d t*p ≤ 2*l*(T-t)) : p=0 := by
  have hh : a*(a-l)*T*p^2 ≤ (2*l)^2*(T-T) := by
    apply ge_of_tendsto (f:=fun t => (2*l)^2*(T-t)) (x:=𝓝[<] T)
      (show Continuous (fun t => (2*l)^2*(T-t)) by fun_prop).continuousWithinAt
    filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
    have ht0 := hs.1.trans ht.1.le
    have hb := H.bp (t:=t) ⟨ht0,ht.2⟩
    have hu := pow_le_pow_left₀ (mul_nonneg hb.le hp) (h t ht) 2
    rw [mul_pow,mul_pow,H.bs ⟨ht0,ht.2.le⟩] at hu
    apply le_of_mul_le_mul_right _ (sub_pos.mpr ht.2)
    have hx := mul_nonneg (mul_nonneg (mul_pos H.ha H.diff).le ht0) (sub_pos.mpr ht.2).le
    linarith only [hu,mul_le_mul_of_nonneg_right H.hd (sq_nonneg p),
      mul_nonneg hx (sq_nonneg p)]
  by_contra hn
  have := H.ha;have := H.diff;have := H.ht
  linarith only [hh,show 0 < a*(a-l)*T*p^2 by positivity]

lemma terminal (h : Rides a l d T w (wall a l d T) X) (hs : s ∈ Ico (0:ℝ) T) :
    0 ≤ ⟪aim a l d s,X s-wall a l d s⟫ := by
  by_contra! hn
  let p := -⟪price a l d s,X s-wall a l d s⟫
  have hp : 0 < p := by
    unfold p price;rw [real_inner_smul_left]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr (H.bp hs)) hn)
  apply hp.ne' (H.end_limit hs hp.le ?_)
  intro t ht
  have ht' : t ∈ Ico (0:ℝ) T := ⟨hs.1.trans ht.1.le,ht.2⟩
  have hb := H.bp ht'
  have hu := H.cone h hs ht' ht.1.le
  have hc : p ≤ (bar a l d t)⁻¹ * (-⟪aim a l d t,X t-wall a l d t⟫) := by
    rw [mul_neg,← real_inner_smul_left];exact neg_le_neg hu
  rw [inv_mul_eq_div,le_div_iff₀ hb,mul_comm p] at hc
  have ht'' := Ico_subset_Icc_self ht'
  have hT := right_mem_Icc.mpr H.ht.le
  have h₁ := h.short t ht'' T hT
  have h₂ := H.arc_short hT ht''
  rw [h.right,abs_sub_comm,abs_of_pos (sub_pos.mpr ht.2)] at h₁
  rw [abs_of_pos (sub_pos.mpr ht.2)] at h₂
  have hu' := abs_real_inner_le_norm (aim a l d t) (X t-wall a l d t)
  rw [aim,ns,one_mul] at hu'
  refine hc.trans ((neg_le_abs _).trans (hu'.trans ?_))
  linarith only [h₁,h₂,norm_sub_le_norm_sub_add_norm_sub (X t) (wall a l d T) (wall a l d t)]

end Lens

end Interp.Anchor
end PL01.Family
