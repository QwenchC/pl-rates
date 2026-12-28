import Papers.GaussShift
/-! Integrability of the first two moments. Tangent inequalities commute with averaging. -/
open Real Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology ENNReal NNReal ContDiff
noncomputable section
namespace PL01.Family.Gauss
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

variable [CompleteSpace E] (F : Smooth E) (s : ℝ)

omit [CompleteSpace E] in
lemma moment1 : Integrable (fun t : E => ‖t‖) (law E) := by
  refine (integrable_weight 0).mono' (by fun_prop) (.of_forall fun t => ?_)
  simp only [zero_mul,Real.exp_zero,mul_one,norm_norm]
  nlinarith only [sq_nonneg (‖t‖-1)]

omit [CompleteSpace E] in
lemma moment2 : Integrable (fun t : E => ‖t‖^2) (law E) := by
  refine (integrable_weight 0).mono' (by fun_prop) (.of_forall fun t => ?_)
  simp

lemma fi (x : E) : Integrable (fun t => F.f (x+s • t)) (law E) := by
  refine ((shifted F s x).exp_moments 0).mono'
    (shifted F s x).continuous.aestronglyMeasurable (.of_forall fun t => ?_)
  simp

lemma gi (x : E) : Integrable (fun t => F.g (x+s • t)) (law E) := by
  have hc : Continuous (fun t : E => F.g (x+s • t)) :=
    F.cont.comp (by fun_prop : Continuous (fun t : E => x+s • t))
  refine ((moment1.const_mul |s|).add (integrable_const ‖F.g x‖)).mono'
    hc.aestronglyMeasurable (.of_forall fun t => ?_)
  have ht := F.lip (x+s • t) x
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at ht
  exact (norm_le_norm_sub_add (F.g (x+s • t)) (F.g x)).trans (add_le_add_left ht _)

lemma lip (x y : E) : ‖grad F s x - grad F s y‖ ≤ ‖x-y‖ := by
  rw [grad,grad,← integral_sub (gi F s x) (gi F s y)]
  apply (norm_integral_le_of_norm_le (integrable_const ‖x-y‖) _).trans
  · simp
  refine .of_forall fun t => ?_
  simpa using F.lip (x+s • t) (y+s • t)

lemma tangent (x y : E) (B : E → ℝ) (hB : Integrable B (law E))
    (h : ∀ t, F.f (x+s • t)+⟪F.g (x+s • t),y-x⟫+B t ≤ F.f (y+s • t)) :
    val F s x+⟪grad F s x,y-x⟫+(∫ t, B t ∂law E) ≤ val F s y := by
  have hi := (gi F s x).inner_const (𝕜:=ℝ) (y-x)
  have hh := integral_mono (((fi F s x).add hi).add hB) (fi F s y) h
  erw [integral_add ((fi F s x).add hi) hB,integral_add (fi F s x) hi] at hh
  change val F s x + (∫ t, ⟪F.g (x+s • t),y-x⟫ ∂law E) + _ ≤ _ at hh
  have he : ⟪grad F s x,y-x⟫ = ∫ t, ⟪F.g (x+s • t),y-x⟫ ∂law E := by
    rw [real_inner_comm,grad,← integral_inner (gi F s x)]
    apply integral_congr_ae
    exact .of_forall fun _ => real_inner_comm _ _
  rw [he]
  exact hh

lemma curvature {ℓ : ℝ} (hℓ : Strong F ℓ) (x y : E) :
    val F s x+⟪grad F s x,y-x⟫+ℓ/2*‖y-x‖^2 ≤ val F s y := by
  have h := tangent F s x y _ (integrable_const (ℓ/2*‖y-x‖^2)) (by
    intro t
    simpa using hℓ (x+s • t) (y+s • t))
  simpa using h

def smooth : Smooth E where
  f := val F s
  g := grad F s
  lip := lip F s
  grad := by
    intro x
    apply grad_of_lower (c:=1/2) (L:=1) (by norm_num) zero_lt_one
    · simpa only [one_mul] using lip F s
    intro u v
    have h := tangent F s u (u+v) _ (integrable_const (-(1/2)*‖v‖^2)) (by
      intro t
      have hh := (abs_le.mp (F.quadratic (u+s • t) v)).1
      rw [add_sub_cancel_left,show u+v+s • t=u+s • t+v by abel]
      linarith only [hh])
    simp only [add_sub_cancel_left,integral_const,probReal_univ,one_smul] at h
    linarith only [h]


end PL01.Family.Gauss
