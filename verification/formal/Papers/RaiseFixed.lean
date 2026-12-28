import Papers.RaiseParameter
/-! Right continuity at a fixed, prescribed step, with no choice of varying step in the conclusion. -/
open Set Real Filter
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace PL01.Family.Raise
open Remote
variable (κ : Param) {v z h d c : ℝ}

theorem vary (hd : 0 < d) (hd' : d < boundary κ) :
    ∃ f g : ℝ → ℝ, ContinuousAt f 0 ∧ ContinuousAt g 0 ∧
      f 0=d ∧ g 0=factor κ (1+d) ∧ ∀ᶠ t in 𝓝 0,
        Nonempty (Pattern (shifted κ t) (f t) (g t)) := by
  rcases lt_or_ge d (critical κ 0) with hl|hl
  · let u := lowSolve κ d
    have hv : u ∈ Ioc 0 (root κ 0) ∧ lowD κ u=d := lowSolve_spec κ hd hl.le
    have hu : u < root κ 0 := lt_of_le_of_ne hv.1.2 (by
      intro he
      have he' := hv.2
      rw [he,lowD_end κ] at he'
      exact hl.ne he'.symm)
    have hh := short_cont κ hv.1.1 hu.le
    refine ⟨fun t => lowD (shifted κ t) u,fun t => lowR (shifted κ t) u,
      hh.1,hh.2,by simpa using hv.2,by simpa using (factor_low κ hd hl.le).symm,?_⟩
    have ht : ∀ᶠ t in 𝓝 0, u < root (shifted κ t) 0 :=
      (root_cont_shift κ le_rfl).eventually (lt_mem_nhds (by simpa using hu))
    exact ht.mono fun t h => low_pattern _ hv.1.1 h.le
  obtain ⟨hz,he⟩ := critSolve_spec κ hl hd'
  refine ⟨fun t => critical (shifted κ t) (critSolve κ d),
    fun t => rho (shifted κ t) (critSolve κ d),crit_cont κ hz,
    ratio_cont κ _ (root_cont_shift κ hz),by simpa using he,?_,
      .of_forall fun _ => critical_case _ hz⟩
  dsimp only
  rw [shift0,← factor_crit κ hz,he]

lemma nearby (hd : d < boundary κ) :
    ∀ᶠ t in 𝓝 0, d < boundary (shifted κ t) := by
  obtain ⟨z,hz,he⟩ := ((eventually_ge_atTop (0:ℝ)).and
    ((critical_limit κ).eventually (lt_mem_nhds hd))).exists
  have ht : ∀ᶠ t in 𝓝 0, d < critical (shifted κ t) z :=
    (crit_cont κ hz).eventually (lt_mem_nhds (by simpa using he))
  exact ht.mono fun _ h => h.trans (critical_lt _ hz)

lemma compare {r : ℝ} (C : Pattern κ d r) (hh : 0 < h) (hh' : h < 2) :
    r^2 - (2*|h-(1+d)|+(h-(1+d))^2) ≤ factor κ h ^ 2 := by
  obtain ⟨F,x,pl,hl,hn,_,hx,he⟩ := (Pattern.exact_rate.{0} C).2
  have h1 := (normalized_rate κ hh).1 F pl hl hn x 1
  have h2 := he 1
  rw [Function.iterate_one,pow_one] at h1 h2
  apply le_of_mul_le_mul_right _ hx
  linarith only [h1,h2,PL01.compare_step F hn x hh hh' (1+d)]

theorem improve (hd : 0 < d) (hd' : d < boundary κ) (N : ℕ)
    (hc : c < (factor κ (1+d)^2)^N) :
    ∃ k : Param, κ.p < k.p ∧ k.lower=κ.lower ∧ d < boundary k ∧
      c < (factor k (1+d)^2)^N := by
  obtain ⟨f,g,hf,hg,he,he',hp⟩ := vary κ hd hd'
  let H (t : ℝ) := (g t)^2 - (2*|(1+d)-(1+f t)|+((1+d)-(1+f t))^2)
  have h0 : ContinuousAt H 0 := by unfold H; fun_prop
  have hv : H 0 = factor κ (1+d)^2 := by simp [H,he,he']
  have hz : 0 < H 0 := by
    rw [hv]
    exact sq_pos_of_pos (hd.trans (by
      have h := middle_gap κ (show 1<1+d by linarith) (by linarith only [hd'])
      rw [add_sub_cancel_left] at h
      exact (max_lt_iff.mp h).2))
  have h1 := h0.eventually (lt_mem_nhds hz)
  have h2 := (h0.pow N).eventually (lt_mem_nhds (show c < H 0 ^ N by rwa [hv]))
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',h1',h2',⟨C⟩,h3'⟩ := (ht.and
    ((h1.and (h2.and (hp.and (nearby κ hd')))).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨_,pl_gt κ ht',rfl,h3',h2'.trans_le (pow_le_pow_left₀ h1'.le
    (compare _ C (by positivity) (by linarith only [hd',boundary_lt κ])) N)⟩

end PL01.Family.Raise
