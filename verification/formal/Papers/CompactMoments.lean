import Papers.OneGains
/-! Moment determinacy on the coordinate interval, by real polynomial approximation. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Sphere
variable {x y a b : E} {d n k m : ℕ} {e t u z : ℝ}

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {f g : ℝ → ℝ} {r : ℝ}

def boundedAxis (μ : Measure ℝ) := ∀ᵐ z ∂μ, z ∈ Icc (-1:ℝ) 1

lemma integrable_axis (h : boundedAxis μ) (hf : Continuous f) : Integrable f μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s:=Icc (-1:ℝ) 1) hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (h.mono (fun x hx => hC _ hx))

lemma mean_near (h : boundedAxis μ) (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ x ∈ Icc (-1:ℝ) 1, |f x-g x|<r) :
    |(∫ x, f x ∂μ)-(∫ x, g x ∂μ)| ≤ r := by
  rw [← integral_sub (integrable_axis h hf) (integrable_axis h hg),← Real.norm_eq_abs]
  have he : ∀ᵐ x ∂μ, ‖f x-g x‖ ≤ r :=
    h.mono (fun x hx => by rw [Real.norm_eq_abs]; exact (hn x hx).le)
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const he

theorem by_moments (h : boundedAxis μ) (k : boundedAxis ν)
    (hm : ∀ n : ℕ, (∫ x, x^n ∂μ)=(∫ x,x^n ∂ν)) : μ=ν := by
  have hp (P : Polynomial ℝ) : (∫ x, P.eval x ∂μ)=(∫ x, P.eval x ∂ν) := by
    induction P using Polynomial.induction_on' with
    | add p q ih1 ih2 =>
      simp only [Polynomial.eval_add]
      rw [integral_add (integrable_axis h p.continuous) (integrable_axis h q.continuous),
        integral_add (integrable_axis k p.continuous) (integrable_axis k q.continuous),ih1,ih2]
    | monomial n a =>
      simp only [Polynomial.eval_monomial,integral_const_mul,hm]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have aux (r : ℝ) (hr : 0<r) :
      |(∫ x, f x ∂μ)-(∫ x, f x ∂ν)| ≤ 2*r := by
    obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 f f.continuous.continuousOn r hr
    have h1 := abs_le.mp (mean_near h P.continuous f.continuous hP)
    have h2 := abs_le.mp (mean_near k P.continuous f.continuous hP)
    rw [hp P] at h1
    rw [abs_le]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
  by_contra h0
  have h1 := abs_pos.mpr (sub_ne_zero.mpr h0)
  linarith only [h1,aux _ (div_pos h1 (show (0:ℝ)<3 by norm_num))]

end Sphere

end PL01.Family.Relative.OneQuery.Haar
