import Papers.AxisChoice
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

variable {K H J : Submodule ℝ E} {T S : Rot E}

open scoped Classical
variable {a s l : E} {t : ℝ}

variable {M : ℝ}

lemma charge_safe (k : ℕ) (e t : ℝ) (hm : M=1-z^2) (hp : 0≤M) :
    0 ≤ charge k e t z ∧ charge k e t z ≤ M ∧
    charge k e t z ≤ e^2*(1+t^2+2*t*z) ∧
    (e=1 → charge k e t z=M) ∧
    (k=0 → 0<charge k e t z → charge k e t z=M) := by
  have hx : M≤1+t^2+2*t*z := by linarith only [hm,sq_nonneg (t+z)]
  have he : 0 ≤ e^2*(1+t^2+2*t*z) := mul_nonneg (sq_nonneg _) (hp.trans hx)
  have hu : e=1 → M ≤ e^2*(1+t^2+2*t*z) := by rintro rfl;simpa
  rw [hm] at *
  cases k with
  | zero =>
    simp only [charge,signPrice]
    split
    next h => exact ⟨hp,le_rfl,h,fun _ => rfl,fun _ _ => rfl⟩
    next h => exact ⟨le_rfl,hp,he,fun t => (h (hu t)).elim,fun _ t => (lt_irrefl _ t).elim⟩
  | succ k =>
    exact ⟨le_min hp he,min_le_left _ _,min_le_right _ _,fun g => min_eq_left (hu g),
      fun h => (Nat.succ_ne_zero _ h).elim⟩

lemma charge_start (k : ℕ) (he : 0≤e) (he' : e≤1) (hz : z=√(1-e^2)) :
    charge k e 0 z=e^2 := by
  have h : 1-z^2=e^2 := by rw [hz,sq_sqrt (by nlinarith)];ring
  cases k <;> simp [charge,Sphere.price,signPrice,h]

lemma charge_mean (k : ℕ) (he : 0≤e) (he' : e≤1) (ht : 0≤t) :
    L (k+2) e ≤ ∫ z,charge k e t z ∂coords k := by
  cases k with
  | zero =>
    rw [L_two he he']
    exact planar_lower he he' ht
  | succ k =>
    rw [L_def]
    exact off_center k he he' ht

lemma L_cap (k : ℕ) (e : ℝ) : L (k+2) e ≤ e^2 := by
  rw [L_def,← show (∫ _ : ℝ, e^2 ∂coords k)=e^2 by simp]
  apply integral_mono_ae (charge_int _ _ _) (integrable_const _)
  filter_upwards [coords_support k] with z hz
  have hm : 0≤1-z^2 := by nlinarith [hz.1,hz.2]
  simpa using (charge_safe k e 0 (z:=z) rfl hm).2.2.1

lemma L_upper (k : ℕ) (he : 0≤e) (he' : e≤1) : L (k+2) e ≤ 1 :=
  (L_cap _ _).trans (by nlinarith)

lemma axis_lower (ha : a ∈ K) (hn : ‖a‖=1) (hd : finrank ℝ K=k+2)
    (he : 0≤e) (he' : e≤1) (x : E) :
    ENNReal.ofReal (L (k+2) e) ≤
      ∫⁻ R : free K, ENNReal.ofReal (charge k e (‖K.starProjection x‖/‖s‖)
        ⟪a,dir e K.starProjection a (act (R:Rot E) x)⟫) ∂law (free K) := by
  by_cases hx : K.starProjection x=0
  · have hv (R : free K) : K.starProjection (act (R:Rot E) x)=0 := by
      rw [comm_proj,hx,map_zero]
    have hh (R : free K) := charge_start k he he' (dir_init he he' (by omega) ha hn (hv R)).2.2
    simp only [hx,norm_zero,zero_div,hh,lintegral_const,measure_univ,mul_one]
    exact ENNReal.ofReal_le_ofReal (L_cap _ _)
  simp_rw [fun R : free K => dir_orbit R hx e a]
  let t := ‖K.starProjection x‖/‖s‖
  have hu : ray (K.starProjection x) ∈ K := K.smul_mem _ (K.starProjection_apply_mem _)
  rw [free_coord (f:=fun z => ENNReal.ofReal (charge k e (‖K.starProjection x‖/‖s‖) z)) ha hn hu (ray_unit hx) hd
    (ENNReal.measurable_ofReal.comp (charge_meas k e t))]
  have hc : 0 ≤ᵐ[coords k] charge k e t := by
    filter_upwards [coords_support k] with z hz
    exact (charge_safe k e t (z:=z) rfl (by nlinarith [hz.1,hz.2])).1
  change _ ≤ ∫⁻ z, ENNReal.ofReal (charge k e t z) ∂coords k
  rw [← ofReal_integral_eq_lintegral_ofReal (charge_int k e t) hc]
  exact ENNReal.ofReal_le_ofReal (charge_mean k he he' (by unfold t;positivity))

end PL01.Family.Relative.OneQuery.Haar.Many
