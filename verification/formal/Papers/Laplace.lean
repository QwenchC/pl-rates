import Papers.LaplaceCoeff
/-! A global real power series for a Gaussian Laplace transform. -/
open Real Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology ENNReal NNReal ContDiff
noncomputable section
namespace PL01.Family.Gauss
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

def transform (f : E → ℝ) (y : E) := ∫ t, f t * exp ⟪t,y⟫ ∂law E

lemma e_series (s a : ℝ) :
    HasSum (fun n : ℕ => a * (s^n / (n.factorial:ℝ))) (a * exp s) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp s).mul_left _

variable {f : E → ℝ}

lemma Growth.power (h : Growth f) :
    HasFPowerSeriesOnBall (transform f) (series f) 0 ⊤ := by
  refine ⟨h.radius.ge,by simp,?_⟩
  intro y _
  simp only [zero_add, series,ContinuousMultilinearMap.integral_apply (h.int _),term_eq]
  have hf := h.continuous
  let b := fun (n : ℕ) (t : E) => ‖f t‖ * ((‖y‖*‖t‖)^n / (n.factorial:ℝ))
  have hb (t : E) : HasSum (fun n => b n t) (‖f t‖ * exp (‖y‖*‖t‖)) := e_series _ _
  apply hasSum_integral_of_dominated_convergence b _ _ (.of_forall fun t => (hb t).summable)
  · simp only [(hb _).tsum_eq]
    exact h.exp_moments _
  · exact .of_forall fun _ => e_series _ _
  · intro n
    fun_prop
  · intro n
    refine .of_forall fun t => ?_
    rw [norm_mul,norm_div,norm_pow,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_inner_le_norm t y).trans_eq (mul_comm _ _)) _) (Nat.cast_nonneg _)

theorem Growth.analytic (h : Growth f) (y : E) : AnalyticAt ℝ (transform f) y :=
  h.power.analyticOnNhd _ (edist_lt_top _ _)

end PL01.Family.Gauss
