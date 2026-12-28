import Papers.TailBasin
import PL01.Approx
/-! Normalized radial Gaussian and exponential moments for quadratic growth. -/
open Real Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology ENNReal NNReal ContDiff
noncomputable section
namespace PL01.Family.Gauss
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D]

def vol (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  π ^ ((Module.finrank ℝ E : ℝ)/2)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma vpos : 0 < vol E := by unfold vol; positivity

def ρ (t : E) := exp (-‖t‖^2) / vol E

def law (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  volume.withDensity (fun t : E => ENNReal.ofReal (ρ t))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma positive (t : E) : 0 < ρ t := div_pos (exp_pos _) vpos

lemma weighted (f : E → D) :
    ∫ t, f t ∂law E = ∫ t, ρ t • f t := by
  rw [law, integral_withDensity_eq_integral_toReal_smul (by unfold ρ; fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (positive _).le]

lemma weighted_iff (f : E → D) :
    Integrable f (law E) ↔ Integrable (fun t => ρ t • f t) volume := by
  rw [law, integrable_withDensity_iff_integrable_smul' (by unfold ρ; fun_prop)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (positive _).le]

instance prob : IsProbabilityMeasure (law E) := by
  apply isProbabilityMeasure_iff_real.mpr
  have h := weighted (fun _ : E => (1:ℝ))
  simp only [integral_const,smul_eq_mul,mul_one,ρ,integral_div] at h
  rw [h]
  have e := GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=E) (b:=1) one_pos
  simp only [neg_mul,one_mul,div_one] at e
  exact div_eq_of_eq_mul (vpos.ne') (by rw [e,one_mul];rfl)

lemma neg (f : E → D) :
    ∫ t, f (-t) ∂law E = ∫ t, f t ∂law E := by
  rw [weighted,weighted,← integral_neg_eq_self (fun t : E => ρ t • f t) volume]
  simp [ρ]

lemma radial {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : E => exp (-b * ‖t‖^2)) volume := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b:=(b:ℂ))
    (by simpa using hb) 0 (0:E)).norm
  simpa only [zero_mul,add_zero,Complex.norm_exp,← Complex.ofReal_pow,← Complex.ofReal_neg,
    ← Complex.ofReal_mul,Complex.ofReal_re] using h

lemma growth (a : ℝ) (R : ℝ) :
    (1+a^2) * exp (R*a) * exp (-a^2) ≤
    4 * exp (R^2) * exp (-(1/2:ℝ)*a^2) := by
  have h1 : 1+a^2 ≤ 4*exp (a^2/4) := by linarith only [add_one_le_exp (a^2/4)]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1
    (exp_pos _).le) (exp_pos _).le)
  rw [mul_assoc 4,mul_assoc 4,← exp_add,← exp_add,mul_assoc 4,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith [sq_nonneg (R-a/2)])) (by norm_num)

lemma integrable_weight (R : ℝ) :
    Integrable (fun t : E => (1+‖t‖^2)*exp (R*‖t‖)) (law E) := by
  rw [weighted_iff]
  refine ((radial (E:=E) (b:=1/2) (by norm_num)).const_mul
    (4*exp (R^2) / vol E)).mono' (by unfold ρ; fun_prop) (.of_forall ?_)
  intro t
  have h := positive t
  rw [smul_eq_mul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  unfold ρ
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (exp _)]
  exact div_le_div_of_nonneg_right (growth _ R) vpos.le


end PL01.Family.Gauss
