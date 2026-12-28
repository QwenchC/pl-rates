import Papers.CyclicAxes
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}

open Submodule Sphere
variable {u v x y b w g : E} {F : Smooth E} {τ z c q : ℝ}

def ray (x : E) := ‖x‖⁻¹ • x

lemma ray_meas : Measurable (ray (E:=E)) := by unfold ray;fun_prop

section
omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E]
lemma ray_unit (hx : x≠0) : ‖ray x‖=1 := NormedSpace.norm_normalize hx

lemma ray_restore (x : E) : ‖x‖ • ray x=x := by
  by_cases hx : x=0
  · simp [hx]
  rw [ray,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]

lemma ray_scale (hc : 0<c) (x : E) : ray (c • x)=ray x := by
  rw [ray,ray,norm_smul,Real.norm_eq_abs,abs_of_pos hc,smul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ hc.ne',mul_one]
end

section
omit [BorelSpace E] [MeasurableSpace E]
lemma planar_sign (hd : finrank ℝ E=2) (hu : ‖u‖=1)
    (hx : ⟪x,u⟫=0) (hy : ⟪y,u⟫=0) (h : ‖y-x‖<‖x‖) :
    ray y=ray x := by
  have hx' : x≠0 := by rintro rfl;simp at h;exact (norm_nonneg _).not_gt h
  have hu' : u≠0 := by rintro rfl;simp at hu
  have hf := (ℝ ∙ u).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hu',hd] at hf
  have hp : ℝ ∙ x = (ℝ ∙ u)ᗮ :=
    eq_of_le_of_finrank_eq
      (span_le.mpr (singleton_subset_iff.mpr (mem_orthogonal_singleton_iff_inner_left.mpr hx)))
      (by rw [finrank_span_singleton hx'];omega)
  have hy' : y ∈ ℝ ∙ x := by rw [hp];exact mem_orthogonal_singleton_iff_inner_left.mpr hy
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy'
  rw [show c • x-x=(c-1) • x by module,norm_smul,Real.norm_eq_abs] at h
  have hc : |c-1|<1 := lt_of_mul_lt_mul_right (by simpa using h) (norm_nonneg x)
  exact ray_scale (by linarith only [(abs_lt.mp hc).1]) x

lemma sign_error (hd : finrank ℝ E=2) (hu : ‖u‖=1)
    (hx : ⟪x,u⟫=0) (hy : ⟪y,u⟫=0) (h : ‖y-x‖<‖x‖)
    (hc : 0≤c) (hz : |‖x‖^2-c|≤z) :
    ‖√c • ray y-x‖^2 ≤ z := by
  have hx' : x≠0 := by rintro rfl;simp at h;exact (norm_nonneg _).not_gt h
  rw [planar_sign hd hu hx hy h,
    show √c • ray x-x=(√c-‖x‖) • ray x by rw [sub_smul,ray_restore],
    norm_smul,Real.norm_eq_abs,ray_unit hx',mul_one,sq_abs]
  rcases abs_le.mp hz with ⟨h₁,h₂⟩
  rcases le_total ‖x‖ (√c) with h3|h3
  · nlinarith only [h₁,sq_sqrt hc,mul_le_mul_of_nonneg_left h3 (norm_nonneg x)]
  nlinarith only [h₂,sq_sqrt hc,mul_le_mul_of_nonneg_left h3 (sqrt_nonneg c)]
end

end PL01.Family.Relative.OneQuery.Haar.Many
