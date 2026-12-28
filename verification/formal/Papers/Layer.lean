import Papers.ScaledWalk
/-! Paper III §4. Integration by parts for finite positive weights, including all
endpoint atoms. The path parameter is scaled onto [0,1]. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace TwoQuery.Dual
open Interp MeasureTheory
variable {a b t : ℝ}


abbrev timeMeasure : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)

structure Weight where
  μ : Measure ℝ
  finite : IsFiniteMeasure μ
  range : ∀ᵐ u ∂μ, u ∈ Icc (0:ℝ) 1

attribute [instance] Weight.finite

namespace Weight
variable (w : Weight)

def density (t : ℝ) := w.μ.real (Iio t)
def total := w.μ.real univ

lemma density_pos (t : ℝ) : 0 ≤ w.density t := measureReal_nonneg
lemma total_pos : 0 ≤ w.total := measureReal_nonneg
lemma monotone : Monotone w.density := fun _ _ h => measureReal_mono (Iio_subset_Iio h)
lemma density_le (t : ℝ) : w.density t ≤ w.total := measureReal_mono (subset_univ _)

open scoped Classical in
def kernel (g : ℝ → ℝ) (u t : ℝ) := if u<t then g t else 0

lemma integrable_kernel {g : ℝ → ℝ} (hg : Integrable g timeMeasure) :
    Integrable (Function.uncurry (kernel g)) (w.μ.prod timeMeasure) := by
  have h := (hg.comp_snd w.μ).indicator
    (show MeasurableSet {x : ℝ × ℝ | x.1 < x.2} from measurableSet_lt measurable_fst measurable_snd)
  exact h.congr (Eventually.of_forall (fun x => by rcases x with ⟨u,t⟩;simp [indicator,kernel]))

lemma at_time (g : ℝ → ℝ) (t : ℝ) : (∫ u, kernel g u t ∂w.μ) = w.density t * g t := by
  have h : (fun u => kernel g u t) = (Iio t).indicator (fun _ => g t) := by
    ext x
    simp [kernel,indicator]
  rw [h,integral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul,density]

lemma tail (g : ℝ → ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    (∫ t, kernel g u t ∂timeMeasure) = ∫ t in u..1, g t := by
  have h : kernel g u = (Ioi u).indicator g := by
    ext x
    simp [kernel,indicator]
  rw [h,integral_indicator measurableSet_Ioi,intervalIntegral.integral_of_le hu.2,
    timeMeasure,Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi u ∩ Ioc (0:ℝ) 1 = Ioc u 1 := by
    ext x
    simp only [mem_inter_iff,mem_Ioi,mem_Ioc]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hu.1.trans_lt h.1,h.2⟩⟩
  rw [he]

theorem parts {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 1) :
    Integrable f w.μ ∧ Integrable (fun t => w.density t * deriv f t) timeMeasure ∧
    (∫ t, w.density t * deriv f t ∂timeMeasure) = w.total*f 1 - ∫ u, f u ∂w.μ := by
  have hg : Integrable (deriv f) timeMeasure := hf.intervalIntegrable_deriv.1
  have hi := w.integrable_kernel hg
  have ht : (fun u => ∫ t, kernel (deriv f) u t ∂timeMeasure) =ᵐ[w.μ] (fun u => f 1 - f u) := by
    filter_upwards [w.range] with u hu
    rw [tail _ hu]
    apply AbsolutelyContinuousOnInterval.integral_deriv_eq_sub
    exact hf.mono (by rw [uIcc_of_le hu.2,uIcc_of_le zero_le_one];exact Icc_subset_Icc hu.1 le_rfl)
  have hf' : Integrable (fun u => f 1 - f u) w.μ := hi.integral_prod_left.congr ht
  have hf'' : Integrable f w.μ := by
    exact ((integrable_const (f 1)).sub hf').congr (Eventually.of_forall (fun x => by simp))
  have hr : (fun t => ∫ u, kernel (deriv f) u t ∂w.μ) =
      (fun t => w.density t * deriv f t) := funext (w.at_time (deriv f))
  refine ⟨hf'',?_,?_⟩
  · rw [← hr]
    exact hi.integral_prod_right
  rw [← hr,← integral_integral_swap hi,integral_congr_ae ht,
    integral_sub (integrable_const _) hf'',integral_const,smul_eq_mul,total]

end Weight
end TwoQuery.Dual
end PL01.Family
