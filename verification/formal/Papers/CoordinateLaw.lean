import Papers.SineMoments
import Papers.MomentStep
/-! Density of the first coordinate of a Haar direction by exact moment matching. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Sphere
variable {x y a b : E} {d n k m : ℕ} {e t u z : ℝ}


theorem moment_eq (ha : ‖a‖=1) (hx : ‖x‖=1) (hd : finrank ℝ E = k+2) (n : ℕ) :
    moment a x n=beta k n/area k := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have hb : beta k 0=area k := by simp [beta,area]
    rw [hb,div_self (area_pos _).ne']
    simp [moment]
  | one => rw [odd_base,beta_one,zero_div]
  | more n hn _ =>
    apply mul_left_cancel₀ (show (k:ℝ)+n+2 ≠ 0 by positivity)
    rw [moment_next ha hx hd,hn,← mul_div_assoc,← mul_div_assoc,beta_next]

theorem law_eq (ha : ‖a‖=1) (hx : ‖x‖=1) (hd : finrank ℝ E = k+2) :
    (avg E).map (axis a x)=coords k := by
  have hf := (axis_cont a x).measurable
  have : IsProbabilityMeasure ((avg E).map (axis a x)) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hb : boundedAxis ((avg E).map (axis a x)) :=
    (ae_map_iff hf.aemeasurable (show MeasurableSet {z | z ∈ Icc (-1:ℝ) 1} from measurableSet_Icc)).mpr
      (Eventually.of_forall (axis_mem ha hx))
  apply by_moments hb (coords_support _)
  intro j
  have hm : Measurable (fun z : ℝ => z^j) := by fun_prop
  rw [integral_map hf.aemeasurable hm.aestronglyMeasurable,coord_integral k hm]
  exact moment_eq ha hx hd j

theorem integral_axis (ha : ‖a‖=1) (hx : ‖x‖=1) (hd : finrank ℝ E = k+2)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ T, f (axis a x T) ∂avg E)=∫ z,f z ∂coords k := by
  rw [← law_eq ha hx hd,integral_map (axis_cont a x).measurable.aemeasurable hf.aestronglyMeasurable]

instance diffuse (k : ℕ) : NullSingletonClass (coords k) where
  measure_singleton u := by
    rw [coords,Measure.map_apply measurable_cos (measurableSet_singleton _)]
    apply withDensity_absolutelyContinuous
    rw [arc,Measure.restrict_apply (measurable_cos (measurableSet_singleton _))]
    apply measure_mono_null _ (measure_singleton (arccos u))
    rintro z ⟨hz,ht⟩
    change cos z = u at hz
    rw [mem_singleton_iff,← hz,arccos_cos ht.1.le ht.2]

lemma second_moment (k : ℕ) : ∫ z, z^2 ∂coords k=1/((k:ℝ)+2) := by
  rw [coord_integral k (f:=fun z => z^2) (by fun_prop)]
  have h := beta_next k 0
  have hb : beta k 0=area k := by simp [beta,area]
  simp only [Nat.cast_zero,add_zero,zero_add,hb,one_mul] at h
  change beta k 2/area k=_
  rw [div_eq_div_iff (area_pos _).ne' (by positivity)]
  linarith only [h]

end Sphere

end PL01.Family.Relative.OneQuery.Haar
