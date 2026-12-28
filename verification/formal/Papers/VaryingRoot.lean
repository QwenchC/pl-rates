import Papers.MovingError
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Angular
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {ξ δ c : ℝ}

namespace Strip
variable {K : ℝ → Param} {S : Set ℝ} {f : ℝ → ℝ} (L : Track K S)
include L

lemma follow (hb : 0≤b) (hc : ContinuousOn f S)
    (hs : ∀ h∈S,critical (K h) 0≤f h ∧ f h≤critical (K h) b) :
    ∃ Z : ℝ → ℝ, ContinuousOn Z S ∧
      ∀ h∈S,Z h∈Icc 0 b ∧ critical (K h) (Z h)=f h := by
  let Z h := critSolve (K h) (f h)
  have hz (h : ℝ) (hh : h∈S) : 0≤Z h ∧ critical (K h) (Z h)=f h := by
    exact critSolve_spec _ (hs h hh).1 ((hs h hh).2.trans_lt (critical_lt _ hb))
  refine ⟨Z,?_,?_⟩
  · intro h hh
    apply tendsto_order.mpr
    constructor
    · intro v hv
      rcases lt_or_ge v 0 with h0|h0
      · filter_upwards [self_mem_nhdsWithin] with k hk
        exact h0.trans_le (hz k hk).1
      have he := critical_mono (K h) h0 (hz h hh).1 hv
      have ht := (L.span_at h0 h hh).eventually_lt (hc h hh) (he.trans_eq (hz h hh).2)
      filter_upwards [self_mem_nhdsWithin,ht] with k hk hx
      exact ((critical_mono (K k)).lt_iff_lt h0 (hz k hk).1).mp (hx.trans_eq (hz k hk).2.symm)
    intro v hv
    have h0 := ((hz h hh).1.trans hv.le)
    have he := critical_mono (K h) (hz h hh).1 h0 hv
    have ht := (hc h hh).eventually_lt (L.span_at h0 h hh) ((hz h hh).2.symm.trans_lt he)
    filter_upwards [self_mem_nhdsWithin,ht] with k hk hx
    exact ((critical_mono (K k)).lt_iff_lt (hz k hk).1 h0).mp ((hz k hk).2.trans_lt hx)
  intro h hh
  have ht := hz h hh
  exact ⟨⟨ht.1,((critical_mono (K h)).le_iff_le ht.1 (show (0:ℝ)≤b from hb)).mp
    (ht.2.le.trans (hs h hh).2)⟩,ht.2⟩

end Strip

lemma ceiling (hc : c∈Ioo (-1:ℝ) 1) :
    ∃ b>0, ∀ κ, crossingCos κ b<c := by
  have hp := Real.arccos_pos.mpr hc.2
  have hq := Real.arccos_lt_pi.mpr hc.1
  let t := arccos c/2
  have hl : 0<t := half_pos hp
  have hr : t<π/2 := by unfold t;linarith only [hq]
  have hn : -(π/2)<t := by linarith only [pi_pos,hl]
  have h : arctan (tan t)=t := arctan_tan hn hr
  have hu := tan_pos_of_pos_of_lt_pi_div_two hl hr
  refine ⟨_,hu,?_⟩
  intro κ
  have hr' := root_gt κ hu.le
  have A := angle_mono κ (tan t) hr'
  rw [angle_start,h] at A
  have B := (Direct.endpoint κ hu.le).half
  rw [crossingCos,h]
  apply lt_of_lt_of_eq _ (cos_arccos hc.1.le hc.2.le)
  apply cos_lt_cos_of_nonneg_of_le_pi (arccos_nonneg _)
  · linarith only [B,hr]
  unfold t at A ⊢
  linarith only [A]

lemma eventual (ξ : ℝ) (hd : 0<δ) :
    ∃ b>0, ∀ h∈Icc (1:ℝ) 2, ∀ κ, crossingCos κ b<targetCos ξ δ h := by
  obtain ⟨h,_,hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (1:ℝ)≤2 from one_le_two)) (target_cont ξ hd).continuousOn
  obtain ⟨b,hb,hb'⟩ := ceiling (target_between hd ξ h)
  exact ⟨b,hb,fun _ hx κ => (hb' κ).trans_le (hmin hx)⟩

end Relative.Angular
end PL01.Family
