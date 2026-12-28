import Family.Upper
/-! Differentiating a continuous root from its two partial derivatives. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family

lemma secant {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) (x y : ℝ) :
    ∃ c ∈ uIcc x y, (y-x)*g c = f y-f x := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (h x).continuousAt)
  rcases lt_trichotomy x y with hxy|hxy|hxy
  · obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope f g hxy hc.continuousOn (fun t _ => h t)
    exact ⟨c,mem_uIcc_of_le hc'.1.le hc'.2.le,by rw [he,mul_div_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]⟩
  · exact ⟨x,left_mem_uIcc,by simp [hxy]⟩
  obtain ⟨c,hc',he⟩ := exists_hasDerivAt_eq_slope f g hxy hc.continuousOn (fun t _ => h t)
  refine ⟨c,mem_uIcc.mpr (Or.inr ⟨hc'.1.le,hc'.2.le⟩),?_⟩
  linarith only [(eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp he]

lemma implicit_derivative {f g : ℝ → ℝ → ℝ} {v : ℝ → ℝ} {s x : ℝ}
    (hf : HasDerivAt (fun z => f z (v s)) x s)
    (hg : ∀ z t, HasDerivAt (f z) (g z t) t)
    (hc : Continuous (fun z : ℝ × ℝ => g z.1 z.2))
    (hv : ContinuousAt v s) (he : ∀ᶠ t in 𝓝 s, f t (v t) = 0)
    (hpos : 0 < g s (v s)) : HasDerivAt v (-x / g s (v s)) s := by
  choose c hc' he' using fun t => secant (hg t) (v s) (v t)
  have ht : Tendsto c (𝓝 s) (𝓝 (v s)) := by
    have hh : Tendsto (fun _ : ℝ => v s) (𝓝 s) (𝓝 (v s)) := tendsto_const_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hh.min hv)
      (by simpa using hh.max hv) (fun t => (hc' t).1) (fun t => (hc' t).2)
  have hy : Tendsto (fun t => g t (c t)) (𝓝 s) (𝓝 (g s (v s))) :=
    (hc.tendsto (s,v s)).comp (tendsto_id.prodMk_nhds ht)
  have hx := dslope_limit hf
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (tendsto_nhdsWithin_of_tendsto_nhds (hx.neg.div hy hpos.ne')).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he,
    mem_nhdsWithin_of_mem_nhds (hy.eventually_const_lt hpos)] with t ht' hf' hp
  have hts : t-s ≠ 0 := sub_ne_zero.mpr (by simpa using ht')
  have heq : (t-s)*dslope (fun z => f z (v s)) s t = f t (v s)-f s (v s) :=
    sub_smul_dslope _ s t
  change -dslope (fun z => f z (v s)) s t/g t (c t) = _
  rw [slope_def_field,div_eq_div_iff hp.ne' hts]
  linarith only [heq,he' t,he.self_of_nhds,hf']

end PL01.Family
