import Family.XRatio
/-! Continuity and scalar inversion of the weighted rate. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

lemma price_cont (H : Valid p ℓ) (h : ℝ) : ContinuousOn (price p ℓ h) (Ioo 0 1) := by
  intro a ha
  have A : Lag a := ⟨ha.1,ha.2⟩
  let P := price p ℓ h
  let q (b : ℝ) := (1-a)^2*P a/(1-b)^2
  have hc : ContinuousAt q a := by
    have h0 := A.gap.ne'
    unfold q
    fun_prop (disch := positivity)
  have he : q a=P a := by
    unfold q
    have := A.gap
    field_simp
  have low : Tendsto (fun b => min (P a) (q b)) (𝓝[Ioo 0 1] a) (𝓝 (P a)) := by
    have hh := (tendsto_const_nhds (x:=P a) (f:=𝓝[Ioo 0 1] a)).min hc.continuousWithinAt
    simpa only [he,min_self] using hh
  have high : Tendsto (fun b => max (P a) (q b)) (𝓝[Ioo 0 1] a) (𝓝 (P a)) := by
    have hh := (tendsto_const_nhds (x:=P a) (f:=𝓝[Ioo 0 1] a)).max hc.continuousWithinAt
    simpa only [he,max_self] using hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [self_mem_nhdsWithin] with b hb
    have B : Lag b := ⟨hb.1,hb.2⟩
    rcases le_total a b with h₁|h₁
    · exact (min_le_left _ _).trans (price_mono A B h₁ H h)
    · have := B.gap
      apply (min_le_right _ _).trans
      apply (div_le_iff₀ (by positivity : 0<(1-b)^2)).mpr
      rw [mul_comm _ ((1-b)^2)]
      exact price_ratio B A h₁ H h
  · filter_upwards [self_mem_nhdsWithin] with b hb
    have B : Lag b := ⟨hb.1,hb.2⟩
    rcases le_total b a with h₁|h₁
    · exact (price_mono B A h₁ H h).trans (le_max_left _ _)
    · have := B.gap
      apply le_trans _ (le_max_right _ _)
      apply (le_div_iff₀ (by positivity : 0<(1-b)^2)).mpr
      rw [mul_comm _ ((1-b)^2)]
      exact price_ratio A B h₁ H h

def weighted (p ℓ h α : ℝ) := α^2 * price p ℓ h α

lemma weighted_ivt (H : Valid p ℓ) (C : Lag α) (h : ℝ) (ht : 0<t)
    (h1 : t ≤ weighted p ℓ h α) :
    ∃ u, Lag u ∧ weighted p ℓ h u=t := by
  have hc : ContinuousAt (fun u : ℝ => u^2*price p ℓ h α) 0 := by fun_prop
  have hu := hc.eventually (gt_mem_nhds (by simpa using ht :
    (0:ℝ)^2*price p ℓ h α<t))
  obtain ⟨b,hb,hb'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT C.pos)).and
    (hu.filter_mono nhdsWithin_le_nhds)).exists
  have B : Lag b := ⟨hb.1,hb.2.trans C.lt⟩
  have hf : ContinuousOn (weighted p ℓ h) (Icc b α) :=
    (continuousOn_id.pow 2).mul ((price_cont H h).mono
      (Icc_subset_Ioo B.pos C.lt))
  have h0 : weighted p ℓ h b≤t :=
    (mul_le_mul_of_nonneg_left (price_mono B C hb.2.le H h) (sq_nonneg b)).trans hb'.le
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hb.2.le hf ⟨h0,h1⟩
  exact ⟨u,⟨B.pos.trans_le hu.1,hu.2.trans_lt C.lt⟩,hu'⟩

lemma weighted_separates (H : Valid p ℓ) (C : Lag α) (D : Lag β)
    (hp : 0<weighted p ℓ h α) (hb : α<β) : weighted p ℓ h α<weighted p ℓ h β := by
  have h0 := pos_of_mul_pos_right hp (sq_nonneg α)
  have hu : α^2<β^2 := (sq_lt_sq₀ C.pos.le D.pos.le).mpr hb
  exact (mul_lt_mul_of_pos_right hu h0).trans_le
    (mul_le_mul_of_nonneg_left (price_mono C D hb.le H h) (sq_nonneg β))
end Relative
end PL01.Family
