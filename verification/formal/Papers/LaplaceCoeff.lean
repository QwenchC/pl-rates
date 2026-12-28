import Papers.GaussLaw
/-! Coefficients of the Laplace transform integrated as continuous multilinear maps. -/
open Real Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology ENNReal NNReal ContDiff
noncomputable section
namespace PL01.Family.Gauss
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

open NormedSpace ContinuousMultilinearMap

def term (f : E → ℝ) (n : ℕ) (t : E) : E [×n]→L[ℝ] ℝ :=
  f t • (expSeries ℝ ℝ n).compContinuousLinearMap (fun _ => innerSL ℝ t)

def series (f : E → ℝ) : FormalMultilinearSeries ℝ E ℝ :=
  fun n => ∫ t, term f n t ∂law E

structure Growth (f : E → ℝ) : Prop where
  continuous : Continuous f
  exp_moments : ∀ R : ℝ, Integrable (fun t => ‖f t‖ * Real.exp (R * ‖t‖)) (law E)

variable {f : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma term_eq (n : ℕ) (t y : E) :
    term f n t (fun _ => y) = f t * (⟪t,y⟫^n / (n.factorial:ℝ)) := by
  rw [term,smul_apply,compContinuousLinearMap_apply]
  simp_rw [innerSL_apply_apply,expSeries_apply_eq,smul_eq_mul,div_eq_mul_inv,
    mul_comm ((n.factorial:ℝ)⁻¹)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma term_cont (hf : Continuous f) (n : ℕ) : Continuous (term f n) := by
  let C := compContinuousLinearMapContinuousMultilinear ℝ (fun _ : Fin n => E)
    (fun _ => ℝ) ℝ
  change Continuous (fun t : E => f t • C (fun _ => innerSL ℝ t) (expSeries ℝ ℝ n))
  fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma norm_term (n : ℕ) (t : E) {R : ℝ} (hR : 0 ≤ R) :
    ‖term f n t‖ * R^n ≤ ‖f t‖ * Real.exp (R * ‖t‖) := by
  have h : ‖expSeries ℝ ℝ n‖ ≤ (n.factorial:ℝ)⁻¹ := by
    rw [expSeries,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have m := norm_mkPiAlgebraFin_le (𝕜:=ℝ) (A:=ℝ) (n:=n)
    rw [norm_one,max_self] at m
    exact mul_le_of_le_one_right (by positivity) m
  have hb := (expSeries ℝ ℝ n).norm_compContinuousLinearMap_le (fun _ => innerSL ℝ t)
  simp only [innerSL_apply_norm,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hb
  rw [term,norm_smul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right (hb.trans
    (mul_le_mul_of_nonneg_right h (by positivity))) (pow_nonneg hR n)).trans ?_
  rw [mul_assoc,← mul_pow,mul_comm ‖t‖ R,mul_comm,← div_eq_mul_inv]
  exact pow_div_factorial_le_exp _ (by positivity) _

lemma Growth.int (h : Growth f) (n : ℕ) : Integrable (term f n) (law E) := by
  refine (h.exp_moments 1).mono' (term_cont h.continuous n).aestronglyMeasurable
    (.of_forall fun t => ?_)
  simpa only [one_pow,mul_one] using norm_term (f:=f) n t zero_le_one

lemma Growth.radius (h : Growth f) : (series f).radius = ⊤ := by
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro R
  apply (series f).le_radius_of_bound (∫ t, ‖f t‖ * Real.exp (R * ‖t‖) ∂law E)
  intro n
  have ha : 0 ≤ (R:ℝ) := R.property
  have hb := (h.int n).norm.mul_const ((R:ℝ)^n)
  have hc := integral_mono hb (h.exp_moments R) (fun t => norm_term (f:=f) n t ha)
  rw [integral_mul_const] at hc
  exact (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (pow_nonneg ha n)).trans hc

end PL01.Family.Gauss
