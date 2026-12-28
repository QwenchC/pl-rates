import Family.YSlice
/-! Follow the critical root across the strip and prescribe the angle by continuity. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w C η z a b d : ℝ} {F G : Smooth E} {x y : E}
namespace Track
variable {K : ℝ → Param} {S : Set ℝ} {f : ℝ → ℝ} (D : Track K S)
include D

lemma follow (hc : ContinuousOn f S)
    (hs : ∀ h∈S,critical (K h) 0≤f h ∧ f h≤critical (K h) 1) :
    ∃ Z : ℝ → ℝ, ContinuousOn Z S ∧
      ∀ h∈S,Z h∈Icc 0 1 ∧ critical (K h) (Z h)=f h := by
  let Z h := critSolve (K h) (f h)
  have hz (h : ℝ) (hh : h∈S) : 0≤Z h ∧ critical (K h) (Z h)=f h := by
    exact critSolve_spec _ (hs h hh).1 ((hs h hh).2.trans_lt (critical_lt _ zero_le_one))
  refine ⟨Z,?_,?_⟩
  · intro h hh
    apply tendsto_order.mpr
    constructor
    · intro v hv
      rcases lt_or_ge v 0 with h0|h0
      · filter_upwards [self_mem_nhdsWithin] with k hk
        exact h0.trans_le (hz k hk).1
      have he := critical_mono (K h) h0 (hz h hh).1 hv
      have ht := (D.span_at h0 h hh).eventually_lt (hc h hh) (he.trans_eq (hz h hh).2)
      filter_upwards [self_mem_nhdsWithin,ht] with k hk hx
      exact ((critical_mono (K k)).lt_iff_lt h0 (hz k hk).1).mp (hx.trans_eq (hz k hk).2.symm)
    intro v hv
    have h0 := ((hz h hh).1.trans hv.le)
    have he := critical_mono (K h) (hz h hh).1 h0 hv
    have ht := (hc h hh).eventually_lt (D.span_at h0 h hh) ((hz h hh).2.symm.trans_lt he)
    filter_upwards [self_mem_nhdsWithin,ht] with k hk hx
    exact ((critical_mono (K k)).lt_iff_lt (hz k hk).1 h0).mp ((hz k hk).2.trans_lt hx)
  intro h hh
  have ht := hz h hh
  exact ⟨⟨ht.1,((critical_mono (K h)).le_iff_le ht.1 (show (0:ℝ)≤1 from zero_le_one)).mp
    (ht.2.le.trans (hs h hh).2)⟩,ht.2⟩

end Track

lemma turn_one (κ : Param) : crossingCos κ 1<0 := by
  have ht := tau_gt κ zero_le_one
  rw [crossingCos,root_angle κ zero_le_one,cos_add,cos_arctan,cos_arctan,
    sin_arctan,sin_arctan,div_mul_div_comm,div_mul_div_comm,← sub_div]
  exact div_neg_of_neg_of_pos (by linarith only [ht]) (by positivity)

theorem cross {K : ℝ → Param} {f : ℝ → ℝ} (D : Track K (Icc a b))
    (hc : ContinuousOn f (Icc a b)) (hab : a≤b)
    (ha : f a≤critical (K a) 0) (hb : critical (K b) 1≤f b)
    (he : 0≤e)
    (hh : ∀ h∈Icc a b, f h=critical (K h) 0 → e<crossingCos (K h) 0) :
    ∃ h∈Icc a b, ∃ z∈Ioo 0 1, f h=critical (K h) z ∧ crossingCos (K h) z=e := by
  obtain ⟨s,t,hst,hi,hs,ht,hr⟩ := traversal hc (D.span_at le_rfl) (D.span_at zero_le_one)
    hab ha hb (fun h _ => critical_mono (K h) (le_refl (0:ℝ)) (zero_le_one' ℝ) zero_lt_one)
  obtain ⟨Z,hz,hz'⟩ := (D.mono hi).follow (hc.mono hi) hr
  have hs' := left_mem_Icc.mpr hst
  have ht' := right_mem_Icc.mpr hst
  have hz0 : Z s=0 := (critical_mono (K s)).injOn (hz' s hs').1.1 (le_refl (0:ℝ))
    ((hz' s hs').2.trans hs)
  have hz1 : Z t=1 := (critical_mono (K t)).injOn (hz' t ht').1.1 (zero_le_one' ℝ)
    ((hz' t ht').2.trans ht)
  have hl := (D.mono hi).turn hz (fun x hx => (hz' x hx).1.1)
  have ha' : e < crossingCos (K s) (Z s) := by rw [hz0];exact hh s (hi hs') hs
  have hb' : crossingCos (K t) (Z t)<e := by rw [hz1];exact (turn_one _).trans_le he
  obtain ⟨h,hc',he'⟩ := intermediate_value_Icc' hst hl ⟨hb'.le,ha'.le⟩
  have hm := hz' h hc'
  change crossingCos (K h) (Z h)=e at he'
  refine ⟨h,hi hc',Z h,⟨hm.1.1.lt_of_ne ?_,hm.1.2.lt_of_ne ?_⟩,hm.2.symm,he'⟩
  · intro heq
    rw [← heq] at hm he'
    exact (hh h (hi hc') hm.2.symm).ne he'.symm
  intro heq
  rw [heq] at he'
  exact (turn_one (K h)).not_ge (he.trans he'.ge)

end Relative
end PL01.Family
