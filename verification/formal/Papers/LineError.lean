import Papers.GaussLimit
/-! Uniform control over the entire unbounded search line when rotating the gradient. -/
open Real Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology ENNReal NNReal ContDiff
noncomputable section
namespace PL01.Family.Gauss
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
variable [CompleteSpace E] {F G : Smooth E} {p q R s ℓ H Q r : ℝ} {x y o : E}

def toll (c d : ℝ) := 2*c*d+d^2

lemma toll_bound {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (t : ℝ) :
    c*(1+|t|)*(|t| *d)+(|t| *d)^2/2 ≤ toll c d*(1+t^2) := by
  have h : (1+|t|)*|t| ≤ 2*(1+t^2) := by nlinarith [sq_abs t,sq_nonneg (|t|-1)]
  unfold toll
  rw [mul_pow,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hc hd),
    mul_nonneg (sq_nonneg t) (sq_nonneg d),sq_nonneg d]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma turn_bound {d : ℝ} (hd : ‖G.g x-F.g x‖ ≤ d) (t : ℝ) :
    F.f (step F t x) - F.f (step G t x) ≤ toll ‖F.g x‖ d*(1+t^2) := by
  have hd0 := le_trans (norm_nonneg _) hd
  have hv : ‖step G t x-step F t x‖ ≤ |t| *d := by
    rw [step,step,sub_sub_sub_cancel_left,norm_sub_rev,← smul_sub,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)
  have hg : ‖F.g (step F t x)‖ ≤ ‖F.g x‖*(1+|t|) := by
    have hh := F.lip (step F t x) x
    rw [step,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_eq_abs] at hh
    apply (norm_le_norm_sub_add (F.g (step F t x)) (F.g x)).trans
    unfold step
    linarith
  have he := (abs_le.mp (F.quadratic (step F t x) (step G t x-step F t x))).1
  rw [add_sub_cancel] at he
  have hi := (abs_le.mp (abs_real_inner_le_norm (F.g (step F t x))
    (step G t x-step F t x))).1
  apply le_trans _ (toll_bound (norm_nonneg _) hd0 t)
  linarith only [he,hi,mul_le_mul hg hv (norm_nonneg _) (by positivity),
    pow_le_pow_left₀ (norm_nonneg _) hv 2]

end PL01.Family.Gauss
