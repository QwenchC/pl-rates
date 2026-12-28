import Papers.Arena
/-! One-dimensional almost-everywhere calculus used for the charged clock. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
lemma ae_skip (a : ℝ) : ∀ᵐ s : ℝ, s≠a := by simp [ae_iff]
lemma ae_on {p : ℝ → Prop} (h : ∀ᵐ t : ℝ, t ∈ Ioo a b → p t) :
    ∀ᵐ t : ℝ, t ∈ Icc a b → p t := by
  filter_upwards [ae_skip a,ae_skip b,h] with t ha hb ht
  exact fun h' => ht ⟨h'.1.lt_of_ne ha.symm,h'.2.lt_of_ne hb⟩

lemma slope_sign (hf : HasDerivAt L p s) (hg : HasDerivAt M q s) (h₀ : L s=M s)
    (h : ∀ᶠ t in 𝓝[>] s, L t ≤ M t) : p ≤ q := by
  refine le_of_tendsto_of_tendsto
    ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left (nhdsGT_le_nhdsNE s))
    ((hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsGT_le_nhdsNE s)) ?_
  filter_upwards [h,self_mem_nhdsWithin] with t ht hs
  rw [slope_def_field,slope_def_field,h₀]
  exact div_le_div_of_nonneg_right (by linarith) (sub_pos.mpr hs).le

lemma ae_level (f : ℝ → ℝ) : ∀ᵐ t : ℝ, f t=0 → ∀ q, HasDerivAt f q t → q=0 := by
  apply ae_iff.mpr
  apply measure_mono_null _ (countable_setOfPred_isolated_right_within
    (s:={x | f x=0}) |>.measure_zero volume)
  intro t ht
  simp only [mem_ofPred_eq,not_forall] at ht
  obtain ⟨hf,q,hq,hn⟩ := ht
  refine ⟨hf,?_⟩
  have hmem : ∀ᶠ x in 𝓝[{x | f x=0} ∩ Ioi t] t, f x≠0 :=
    (hq.eventually_ne hn).filter_mono (nhdsWithin_mono t (fun _ h => ne_of_gt h.2))
  apply Filter.empty_mem_iff_bot.mp
  filter_upwards [hmem,self_mem_nhdsWithin] with x hx hm using (hx hm.1).elim

lemma nondec {f : ℝ → ℝ} {k : NNReal} (hl : LipschitzOnWith k f (Icc a b))
    (hab : a ≤ b) (h : ∀ᵐ t : ℝ, t ∈ Ioo a b → 0 ≤ deriv f t) : f a ≤ f b := by
  have hc := LipschitzOnWith.absolutelyContinuousOnInterval (a:=a) (b:=b) (by
    rw [uIcc_of_le hab];exact hl : LipschitzOnWith k f _)
  rw [← sub_nonneg,← hc.integral_deriv_eq_sub]
  exact intervalIntegral.integral_nonneg_of_ae_restrict hab
    ((ae_restrict_iff' measurableSet_Icc).mpr (ae_on h))

lemma noninc {f : ℝ → ℝ} {k : NNReal} (hl : LipschitzOnWith k f (Icc a b))
    (hab : a ≤ b) (h : ∀ᵐ t : ℝ, t ∈ Ioo a b → deriv f t ≤ 0) : f b ≤ f a := by
  apply neg_le_neg_iff.mp
  refine nondec (f:= -f) hl.neg hab ?_
  filter_upwards [h] with t ht hm
  simpa using ht hm

end PL01.Family.Interp.Billiard
