import Papers.UnitGuess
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


lemma attainable (hd : finrank ℝ E=k+2) (hu : ‖u‖=1)
    (ht : 0<τ) (ht' : τ≤1) (he : 0≤e) (he' : e≤1) (hq : 2*e^2+23*τ≤2*q^2)
    (ℓ : ℝ) : L (k+2) q+2*τ ∈ risks E 1 ℓ e := by
  have h₁ : Measurable (fun T : Rot E => act T u) := (cont_orbit u).measurable
  refine ⟨add_nonneg (L_nonneg _ _) (by positivity),Rot E,inferInstance,avg E,
    fun T => τ • act T u,fun T z v => -guess k e τ (act T u) z v,
    inferInstance,measurable_const.smul h₁,guess_rule _ _ _ h₁,?_⟩
  intro F V hV
  obtain ⟨hi,hc⟩ := mean_charge (unit_dir hV.1 hV.2.1) hu hd q
  let f := fun T => charge k q 0 (Sphere.axis (ray (F.g 0)) u T)
  have h2 : Integrable (fun T => f T+2*τ) (avg E) := hi.add (integrable_const _)
  have h3 (T : Rot E) : F.f (-guess k e τ (act T u) (F.f (τ • act T u)) (V (τ • act T u))) ≤
      f T+2*τ := guess_le hd (by rw [LinearIsometryEquiv.norm_map,hu])
    ht ht' he he' hq hV.1 hV.2.1 (hV.2.2.2 _)
  have hn : 0 ≤ᵐ[avg E] fun T => f T+2*τ :=
    Eventually.of_forall (fun T => (hV.1.nn _).trans (h3 T))
  apply (lintegral_mono (fun T => ENNReal.ofReal_le_ofReal (h3 T))).trans
  rw [← ofReal_integral_eq_lintegral_ofReal h2 hn,integral_add hi (integrable_const _),
    integral_const,probReal_univ,one_smul,hc]

lemma L_one (d : ℕ) (hd : 0<d) : L d 1=1-1/(d:ℝ) := by
  match d with
  | 0 => omega
  | 1 => simp [L]
  | 2 =>
    rw [L_two zero_le_one le_rfl,Ltwo,arcsin_one]
    have h := pi_pos
    norm_num
    field_simp
  | k+3 =>
    rw [L_high]
    simp_rw [one_pow,min_eq_left (sub_le_self (1:ℝ) (sq_nonneg _))]
    rw [integral_sub (integrable_const _)
      (integrable_axis (coords_support _) (show Continuous (fun z : ℝ => z^2) by fun_prop)),
      second_moment]
    simp
    ring

lemma charge_hi (k : ℕ) (he : 0≤e) (hq : e≤q) :
    L (k+3) q ≤ L (k+3) e+(q^2-e^2) := by
  have hm := pow_le_pow_left₀ he hq 2
  rw [L_def (k+1),L_def (k+1),← show (∫ _ : ℝ,q^2-e^2 ∂coords (k+1))=q^2-e^2 by simp,
    ← integral_add (charge_int (k+1) e 0) (integrable_const _)]
  apply integral_mono (charge_int (k+1) q 0)
    ((charge_int (k+1) e 0).add (integrable_const _))
  intro z
  simp only [Pi.add_apply,charge,Sphere.price,zero_pow (by decide : 2≠0),zero_mul,mul_zero,add_zero,mul_one,
    ← min_add_add_right,le_min_iff]
  constructor
  · linarith only [min_le_left (1-z^2) (q^2),hm]
  linarith only [min_le_right (1-z^2) (q^2)]

end PL01.Family.Relative.OneQuery.Haar.Many
