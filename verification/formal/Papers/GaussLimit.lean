import Papers.GaussMin
/-! Passage to finite-horizon ratios, with the minimum subtracted. -/
open Real Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology ENNReal NNReal ContDiff
noncomputable section
namespace PL01.Family.Gauss
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

variable [CompleteSpace E] {F : Smooth E} {p q R s ℓ : ℝ} {x y o : E}

variable {u : ℝ → E} {h c : ℝ}

lemma g_lim (F : Smooth E) (hu : Tendsto u (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun s => (normalized F s).g (u s)) (𝓝[>] 0) (𝓝 (F.g x)) := by
  have h1 : Tendsto (slopeErr E) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (slopeErr E) := by unfold slopeErr; fun_prop
    simpa [slopeErr] using hc.continuousWithinAt (s:=Ioi 0) (x:=0) |>.tendsto
  have h2 : Tendsto (fun s => (smooth F s).g (u s) - F.g (u s)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm (fun s => slope_bound F s _) h1
  have h3 := h2.add ((F.cont.tendsto x).comp hu)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add,normalized,Smooth.subtract] using h3

lemma f_lim (B : Basin F p o) (hl : Strong F ℓ) (hu : Tendsto u (𝓝[>] 0) (𝓝 x)) :
    Tendsto (fun s => (normalized F s).f (u s)) (𝓝[>] 0) (𝓝 (F.f x)) := by
  have h1 : Tendsto (valueErr E) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (valueErr E) := by unfold valueErr; fun_prop
    simpa [valueErr] using hc.continuousWithinAt (s:=Ioi 0) (x:=0) |>.tendsto
  have h2 : Tendsto (fun s => (smooth F s).f (u s) - F.f (u s)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm (fun s => value_bound_uniform F s _) h1
  have he := preservation B hl (half_pos B.pos) (half_lt_self B.pos)
  have h4 : Tendsto (fun s => sInf (range (smooth F s).f)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (he.mono fun _ hs => hs.2.1) (he.mono fun _ hs => hs.2.2)
  have h3 := (h2.add ((F.cont_f.tendsto x).comp hu)).sub h4
  simpa only [Function.comp_apply,sub_add_cancel,zero_add,sub_zero,normalized,Smooth.subtract] using h3

lemma trajectory (F : Smooth E) (x : E) (h : ℝ) (N : ℕ) :
    Tendsto (fun s => (step (normalized F s) h)^[N] x) (𝓝[>] 0)
      (𝓝 ((step F h)^[N] x)) := by
  induction N with
  | zero => exact tendsto_const_nhds
  | succ N ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.sub ((g_lim F ih).const_smul h)

theorem approximate (B : Basin F p o) (hl : Strong F ℓ) (hq : 0 < q) (hp : q < p)
    (N : ℕ) (hx : 0 < F.f x) (hc : c*F.f x < F.f ((step F h)^[N] x)) :
    ∃ G : Smooth E, Good G q ℓ ∧ 0 < G.f x ∧ c*G.f x < G.f ((step G h)^[N] x) := by
  have h0 := f_lim (x:=x) B hl (u:=fun _ => x) tendsto_const_nhds
  have h1 := f_lim B hl (trajectory F x h N)
  obtain ⟨s,hs,hx',hc'⟩ := ((preservation B hl hq hp).and
    ((h0.eventually (lt_mem_nhds hx)).and ((h0.const_mul c).eventually_lt h1 hc))).exists
  exact ⟨normalized F s,hs.1,hx',hc'⟩

end PL01.Family.Gauss
