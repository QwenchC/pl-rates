import Family.XIVT
/-! An explicit bracket and the uniquely priced error level. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

lemma iso_lower (C : Lag α) (H : Valid p ℓ) (h : ℝ) :
    ((h-1)/(1-α))^2 ≤ price p ℓ h α := by
  obtain ⟨G,v,hp,hg,hn,_,hv,hd⟩ := quad_path (C.range H) (C.range H).hp' le_rfl (adjusted α h)
  have hr := (exact_rate (C.range H) (adjusted α h)).upper G hp hg hn (v 0) 1
  rw [Function.iterate_one,pow_one,← (hd 0).1,(hd 0).2.1] at hr
  have hi : ((h-1)/(1-α))^2=(1-adjusted α h*1)^2 := by
    have := C.gap
    unfold adjusted
    field_simp
    ring
  rw [hi]
  exact le_of_mul_le_mul_right hr hv

theorem invert (H : Valid p ℓ) (hh : 1<h) (he : 0<e) :
    ∃! α, Lag α ∧ weighted p ℓ h α=(h*e)^2 := by
  have hd := sub_pos.mpr hh
  have ht := mul_pos (zero_lt_one.trans hh) he
  have hn := add_pos hd ht
  let a := h*e/(h-1+h*e)
  have C : Lag a := ⟨div_pos ht hn,(div_lt_one hn).mpr (by linarith only [hd])⟩
  have ha : a*((h-1)/(1-a))=h*e := by
    rw [← mul_div_assoc,div_eq_iff C.gap.ne']
    unfold a
    field_simp
    ring
  have hb : (h*e)^2≤weighted p ℓ h a :=
    (congrArg (·^2) ha.symm).le.trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (iso_lower C H h) (sq_nonneg a))
  have h0 : 0 < (h*e)^2 := pow_pos ht _
  obtain ⟨u,hu,hw⟩ := weighted_ivt H C h h0 hb
  refine ⟨u,⟨hu,hw⟩,?_⟩
  rintro v ⟨hv,hy⟩
  rcases lt_trichotomy u v with hx|hx|hx
  · exact ((weighted_separates H hu hv (hw.symm ▸ h0) hx).ne (hw.trans hy.symm)).elim
  · exact hx.symm
  · exact ((weighted_separates H hv hu (hy.symm ▸ h0) hx).ne (hy.trans hw.symm)).elim

end Relative
end PL01.Family
