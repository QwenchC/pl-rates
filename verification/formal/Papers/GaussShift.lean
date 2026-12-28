import Papers.Laplace
/-! Gaussian smoothing in a finite dimensional real Hilbert space. -/
open Real Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology ENNReal NNReal ContDiff
noncomputable section
namespace PL01.Family.Gauss
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

variable [CompleteSpace E] (F : Smooth E) (s : ℝ)

def val (x : E) := ∫ t, F.f (x + s • t) ∂law E
def grad (x : E) := ∫ t, F.g (x + s • t) ∂law E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma value_bound (x t : E) : ‖F.f (x+s • t)‖ ≤
    (‖F.f x‖ + ‖F.g x‖ * |s| + s^2)*(1+‖t‖^2) := by
  have h := F.quadratic x (s • t)
  have hi := abs_real_inner_le_norm (F.g x) (s • t)
  rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  rw [norm_smul,Real.norm_eq_abs] at hi
  have h1 := mul_nonneg (mul_nonneg (norm_nonneg (F.g x)) (abs_nonneg s))
    (show 0 ≤ 1+‖t‖^2-‖t‖ by nlinarith [sq_nonneg (‖t‖-1)])
  have h2 := mul_nonneg (norm_nonneg (F.f x)) (sq_nonneg ‖t‖)
  have h3 := mul_nonneg (sq_nonneg s) (sq_nonneg ‖t‖)
  rw [Real.norm_eq_abs] at h2
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
  exact ⟨by linarith only [(abs_le.mp h).1,(abs_le.mp hi).1,h1,h2,h3,neg_le_abs (F.f x),sq_nonneg s],
    by linarith only [(abs_le.mp h).2,(abs_le.mp hi).2,h1,h2,h3,le_abs_self (F.f x),sq_nonneg s]⟩

lemma shifted (x : E) : Growth (fun t => F.f (x+s • t)) := by
  have hf : Continuous (fun t => F.f (x+s • t)) := F.cont_f.comp (by fun_prop :
    Continuous (fun t : E => x+s • t))
  refine ⟨hf,fun R => ?_⟩
  apply ((integrable_weight (E:=E) R).const_mul (‖F.f x‖ + ‖F.g x‖ * |s| + s^2)).mono'
    (hf.norm.mul (by fun_prop : Continuous fun t : E => exp (R*‖t‖))).aestronglyMeasurable
  refine .of_forall fun t => ?_
  rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (exp_pos _).le),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (value_bound F s x t) (exp_pos _).le

lemma repr (hs : s ≠ 0) (x : E) :
    val F s x = exp (-‖s⁻¹ • x‖^2) * transform (fun t => F.f (s • t)) ((2:ℝ) • s⁻¹ • x) := by
  let y := s⁻¹ • x
  unfold val transform
  rw [weighted,weighted,← integral_const_mul,← integral_add_right_eq_self
    (fun t => ρ t • F.f (x+s • t)) (-y)]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  have eq : s • y = x := smul_inv_smul₀ hs x
  dsimp only
  rw [smul_add,smul_neg,eq,show x+(s • t+-x)=s • t by abel]
  change ρ (t + -y) • _ = exp (-‖y‖^2) * (ρ t • (_ * exp ⟪t,(2:ℝ) • y⟫))
  simp only [ρ,← sub_eq_add_neg,norm_sub_sq_real,real_inner_smul_right,smul_eq_mul]
  rw [show -(‖t‖^2 - 2*⟪t,y⟫ + ‖y‖^2) = -‖y‖^2 + -‖t‖^2 + 2*⟪t,y⟫ by ring,
    Real.exp_add,Real.exp_add]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
lemma analytic_sq (x : E) : AnalyticAt ℝ (fun z : E => ‖z‖^2) x :=
  (show ContDiff ℝ ω (fun z : E => ‖z‖^2) from contDiff_id.norm_sq ℝ).contDiffAt.analyticAt

lemma analytic (hs : s ≠ 0) (x : E) : AnalyticAt ℝ (val F s) x := by
  have h : Growth (fun t => F.f (s • t)) := by simpa using shifted F s (0:E)
  rw [show val F s = _ from funext (repr F s hs)]
  have hi : AnalyticAt ℝ (fun z : E => s⁻¹ • z) x := analyticAt_const.smul analyticAt_id
  exact (((analytic_sq _).comp hi).neg.rexp).mul
    ((h.analytic _).comp (analyticAt_const.smul hi))

end PL01.Family.Gauss
