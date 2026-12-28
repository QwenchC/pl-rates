import Papers.LineError
/-! A uniform ratio on the search line survives Gaussian smoothing with a small loss. -/
open Real Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology ENNReal NNReal ContDiff
noncomputable section
namespace PL01.Family.Gauss
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
variable [CompleteSpace E] {F G : Smooth E} {p q R s ℓ H Q r : ℝ} {x y o : E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma stable {d e : ℝ} (hq : 0 < q)
    (hs : ∀ t : ℝ, Q*F.f x + p/2*‖(H-t) • F.g x‖^2 ≤ F.f (step F t x))
    (hd : ‖G.g x-F.g x‖ ≤ d) (he : ∀ z, |G.f z - F.f z| ≤ e)
    (h1 : 2*toll ‖F.g x‖ d ≤ p/2*‖F.g x‖^2)
    (h2 : toll ‖F.g x‖ d*(1+2*H^2) + e*(1+q) ≤ (Q-q)*F.f x) (t : ℝ) :
    q*G.f x ≤ G.f (step G t x) := by
  have ht : 0 ≤ toll ‖F.g x‖ d := by
    have hd' := le_trans (norm_nonneg _) hd
    unfold toll
    positivity
  have h := hs t
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  have h3 := mul_le_mul_of_nonneg_left
    (show t^2 ≤ 2*H^2+2*(H-t)^2 by nlinarith [sq_nonneg (2*H-t)]) ht
  linarith only [h,h2,h3,turn_bound hd t,mul_le_mul_of_nonneg_right h1 (sq_nonneg (H-t)),
    mul_le_mul_of_nonneg_left (abs_le.mp (he x)).2 hq.le,(abs_le.mp (he (step G t x))).1]

lemma stable_small (hx : 0 < F.f x) (hp : 0 < p) (hg : 0 < ‖F.g x‖) (hq : q < Q) (H : ℝ) :
    ∀ᶠ s : ℝ in 𝓝[>] 0,
      2*toll ‖F.g x‖ (slopeErr E s) < p/2*‖F.g x‖^2 ∧
      toll ‖F.g x‖ (slopeErr E s)*(1+2*H^2)+2*valueErr E s*(1+q) < (Q-q)*F.f x := by
  have hc : Continuous (fun s => toll ‖F.g x‖ (slopeErr E s)) := by unfold toll slopeErr;fun_prop
  have hV : Continuous (valueErr E) := by unfold valueErr;fun_prop
  have h1 : Continuous (fun s => 2*toll ‖F.g x‖ (slopeErr E s)) := by fun_prop
  have h2 : Continuous (fun s => toll ‖F.g x‖ (slopeErr E s)*(1+2*H^2)+2*valueErr E s*(1+q)) :=
    by fun_prop
  refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (Filter.Eventually.and
    (h1.continuousAt.eventually_lt continuousAt_const ?_)
    (h2.continuousAt.eventually_lt continuousAt_const ?_))
  · simpa [toll,slopeErr] using (show 0 < p/2*‖F.g x‖^2 by positivity)
  · simpa [toll,slopeErr,valueErr] using mul_pos (sub_pos.mpr hq) hx

theorem search (B : Basin F p o) (hl : Strong F ℓ) (hr : 0 < r) (hp : r < p)
    (hx : 0 < F.f x) (h0 : 0 < q) (hq : q < Q)
    (hs : ∀ t : ℝ, Q*F.f x + p/2*‖(H-t) • F.g x‖^2 ≤ F.f (step F t x)) :
    ∃ G : Smooth E, Good G r ℓ ∧ 0 < G.f x ∧ ∀ t : ℝ, q*G.f x ≤ G.f (step G t x) := by
  have h := f_lim (x:=x) B hl (u:=fun _ => x) tendsto_const_nhds
  have hg : 0 < ‖F.g x‖ := by
    have hv := (mul_pos (mul_pos (by norm_num) B.pos) hx).trans_le (B.pl x)
    exact (norm_nonneg _).lt_of_ne (by intro h;rw [← h] at hv;norm_num at hv)
  obtain ⟨s,ha,hx',h1,h2⟩ := ((preservation B hl hr hp).and
    ((h.eventually (lt_mem_nhds hx)).and (stable_small hx B.pos hg hq H))).exists
  refine ⟨normalized F s,ha.1,hx',stable h0 hs (slope_bound F s x) ?_ h1.le h2.le⟩
  intro z
  have hb := abs_le.mp (value_bound_uniform F s z)
  simp only [normalized,Smooth.subtract]
  exact abs_le.mpr ⟨by linarith [ha.2.1,ha.2.2],by linarith [ha.2.1,ha.2.2]⟩

end PL01.Family.Gauss
