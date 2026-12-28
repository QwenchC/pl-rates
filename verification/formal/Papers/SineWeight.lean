import Papers.CompactMoments
/-! The beta law in polar angle, with both endpoints and normalization checked. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Sphere
variable {x y a b : E} {d n k m : ℕ} {e t u z : ℝ}


def area (k : ℕ) := ∫ t in (0:ℝ)..π, (sin t)^k

lemma area_pos (k : ℕ) : 0 < area k :=
  intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_sin.pow k).intervalIntegrable _ _)
    (fun _ ht => pow_pos (sin_pos_of_mem_Ioo ht) _) pi_pos

def weight (k : ℕ) (t : ℝ) := sin t^k/area k
abbrev arc := volume.restrict (Ioc (0:ℝ) π)
def angles (k : ℕ) : Measure ℝ := arc.withDensity (fun t => ENNReal.ofReal (weight k t))
def coords (k : ℕ) := (angles k).map Real.cos

lemma weight_meas (k : ℕ) : Measurable (fun t => ENNReal.ofReal (weight k t)) := by
  unfold weight
  fun_prop

lemma weight_pos (k : ℕ) : 0 ≤ᵐ[arc] weight k := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact div_nonneg (pow_nonneg (sin_nonneg_of_mem_Icc (Ioc_subset_Icc_self ht)) _) (area_pos k).le

instance angles_prob (k : ℕ) : IsProbabilityMeasure (angles k) := by
  constructor
  have hi : Integrable (weight k) arc :=
    (by unfold weight;fun_prop : Continuous (weight k)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [angles,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (weight_pos k)]
  change ENNReal.ofReal (∫ t in Ioc (0:ℝ) π, sin t^k/area k) = 1
  rw [integral_div,← intervalIntegral.integral_of_le pi_pos.le,← area,
    div_self (area_pos k).ne',ENNReal.ofReal_one]

instance coords_prob (k : ℕ) : IsProbabilityMeasure (coords k) :=
  ⟨by rw [coords,Measure.map_apply measurable_cos MeasurableSet.univ,preimage_univ,measure_univ]⟩

lemma coords_support (k : ℕ) : boundedAxis (coords k) := by
  apply (ae_map_iff (μ:=angles k) measurable_cos.aemeasurable
    (show MeasurableSet {z | z ∈ Icc (-1:ℝ) 1} from measurableSet_Icc)).mpr
  exact Eventually.of_forall fun _ => abs_le.mp (abs_cos_le_one _)

theorem angle_integral (k : ℕ) (f : ℝ → ℝ) :
    (∫ t, f t ∂angles k) = (∫ t in (0:ℝ)..π, (sin t)^k*f t)/area k := by
  rw [angles,integral_withDensity_eq_integral_toReal_smul (weight_meas k)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f,
    intervalIntegral.integral_of_le pi_pos.le,← integral_div]
  apply integral_congr_ae
  filter_upwards [weight_pos k] with t ht
  rw [ENNReal.toReal_ofReal ht,smul_eq_mul,weight,div_mul_eq_mul_div]

theorem coord_integral (k : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ z, f z ∂coords k) = (∫ t in (0:ℝ)..π, (sin t)^k*f (cos t))/area k := by
  rw [coords,integral_map measurable_cos.aemeasurable hf.aestronglyMeasurable, angle_integral]

end Sphere

end PL01.Family.Relative.OneQuery.Haar
