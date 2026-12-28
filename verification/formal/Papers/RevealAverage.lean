import Papers.SubgroupLaw
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}

open Submodule Sphere
variable {u v x y b w g : E} {F : Smooth E} {τ z c q : ℝ}

variable {K H J : Submodule ℝ E} {T S : Rot E}

variable {f : Rot E → ℝ≥0∞} {b₀ : ℝ≥0∞}

def meanFree (K : Submodule ℝ E) (f : Rot E → ℝ≥0∞) (T : Rot E) :=
  ∫⁻ R : free K, f (R*T) ∂law (free K)

def beforeQuery (K : Submodule ℝ E) (x : E) (f : Rot E → ℝ≥0∞) (T : Rot E) (R : free K) :=
  ∫⁻ V : hold K x, f ((R:Rot E)*V*T) ∂law (hold K x)

lemma insert_hold (K : Submodule ℝ E) (x : E) (hf : Measurable f) (T : Rot E) :
    (∫⁻ R, beforeQuery K x f T R ∂law (free K))=meanFree K f T := by
  unfold beforeQuery meanFree
  have hm : Measurable (Function.uncurry
      (fun R : free K => fun V : hold K x => f ((R:Rot E)*V*T))) :=
    hf.comp (((measurable_subtype_coe.comp measurable_fst).mul
      (measurable_subtype_coe.comp measurable_snd)).mul_const T)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have hv (V : hold K x) : (∫⁻ R : free K, f ((R:Rot E)*V*T) ∂law (free K)) =
      ∫⁻ R : free K, f ((R:Rot E)*T) ∂law (free K) :=
    lintegral_mul_right_eq_self (μ:=law (free K))
      (fun R : free K => f ((R:Rot E)*T)) (⟨V,V.property.1⟩ : free K)
  simp only [hv,lintegral_const,measure_univ,mul_one]

theorem remaining (R : free K) (h : H ≤ K) (hx : act (R:Rot E) x ∈ Hᗮ)
    (hf : Measurable f) (h₁ : ∀ V : hold K x, b₀ ≤ meanFree H f ((R:Rot E)*V*T)) :
    b₀ ≤ beforeQuery K x f T R := by
  have hm : Measurable (Function.uncurry (fun V : hold K x => fun L : free H =>
      f ((L:Rot E)*((R:Rot E)*V*T)))) :=
    hf.comp ((measurable_subtype_coe.comp measurable_snd).mul
      ((measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).mul_const T))
  have hw (L : free H) :
      (∫⁻ V : hold K x, f ((L:Rot E)*((R:Rot E)*V*T)) ∂law (hold K x))=beforeQuery K x f T R := by
    obtain ⟨U,hu⟩ := conjugate R h hx L
    have he (V : hold K x) :
        (L:Rot E)*((R:Rot E)*V*T)=(R:Rot E)*((U*V:hold K x):Rot E)*T := by
      rw [Subgroup.coe_mul,← mul_assoc,← mul_assoc,hu,mul_assoc (R:Rot E) (U:Rot E)]
    simp_rw [he]
    exact lintegral_mul_left_eq_self (μ:=law (hold K x))
      (fun V : hold K x => f ((R:Rot E)*V*T)) U
  have hh := lintegral_mono (μ:=law (hold K x)) h₁
  unfold meanFree at hh
  rw [lintegral_const,measure_univ,mul_one,lintegral_lintegral_swap hm.aemeasurable] at hh
  simpa only [hw,lintegral_const,measure_univ,mul_one] using hh

lemma unconditional (hf : Measurable f) (h : ∀ T : Rot E, b₀ ≤ meanFree ⊤ f T) :
    b₀ ≤ ∫⁻ T, f T ∂avg E := by
  have hm : Measurable (Function.uncurry (fun T : Rot E =>
      fun R : free (⊤ : Submodule ℝ E) => f (R*T))) :=
    hf.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)
  have hh := lintegral_mono (μ:=avg E) h
  unfold meanFree at hh
  rw [lintegral_const,measure_univ,mul_one,lintegral_lintegral_swap hm.aemeasurable] at hh
  simpa only [lintegral_mul_left_eq_self,lintegral_const,measure_univ,mul_one] using hh

end PL01.Family.Relative.OneQuery.Haar.Many
