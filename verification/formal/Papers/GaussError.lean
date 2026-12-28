import Papers.GaussTangent
/-! Uniform estimates on the objective and gradient. -/
open Real Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology ENNReal NNReal ContDiff
noncomputable section
namespace PL01.Family.Gauss
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

variable [CompleteSpace E] (F : Smooth E) (s : ℝ)

def slopeErr (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : ℝ) :=
  |s| * ∫ t : E, ‖t‖ ∂law E

def valueErr (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (s : ℝ) :=
  (s^2/2) * ∫ t : E, ‖t‖^2 ∂law E

lemma slope_bound (x : E) : ‖(smooth F s).g x - F.g x‖ ≤ slopeErr E s := by
  have ha : (∫ _t : E, F.g x ∂law E) = F.g x := by simp
  change ‖grad F s x - F.g x‖ ≤ _
  rw [grad,← ha,← integral_sub (gi F s x) (integrable_const _),slopeErr,← integral_const_mul]
  apply norm_integral_le_of_norm_le (moment1.const_mul _)
  refine .of_forall fun t => ?_
  simpa only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] using F.lip (x+s • t) x

lemma value_bound_uniform (x : E) : |(smooth F s).f x - F.f x| ≤ valueErr E s := by
  let H := fun t : E => F.f (x+s • t)
  have hH : Integrable H (law E) := fi F s x
  have hN : Integrable (fun t => H (-t)) (law E) := by
    simpa only [H,neg_smul,smul_neg] using fi F (-s) x
  have h0 : (∫ t, (H t+H (-t))/2-F.f x ∂law E) = (smooth F s).f x - F.f x := by
    erw [integral_sub ((hH.add hN).div_const _) (integrable_const _),integral_div,
      integral_add hH hN,neg H,integral_const,probReal_univ,one_smul]
    change (_ + _)/2-_ = (∫ t, H t ∂law E) - F.f x
    ring
  rw [← h0,← Real.norm_eq_abs,valueErr,← integral_const_mul]
  apply norm_integral_le_of_norm_le (moment2.const_mul _)
  refine .of_forall fun t => ?_
  have h1 := F.quadratic x (s • t)
  have h2 := F.quadratic x (s • -t)
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h1
  rw [smul_neg,norm_neg,inner_neg_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h2
  unfold H
  rw [smul_neg,Real.norm_eq_abs,abs_le]
  exact ⟨by linarith only [(abs_le.mp h1).1,(abs_le.mp h2).1],
    by linarith only [(abs_le.mp h1).2,(abs_le.mp h2).2]⟩

end PL01.Family.Gauss
