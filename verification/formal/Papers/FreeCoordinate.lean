import Papers.RevealAverage
/-! Uniform coordinate law on a subspace, by transitivity and double averaging. -/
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


lemma exchange (hx : x ∈ K) (hy : y ∈ K) (he : ‖x‖=‖y‖) :
    ∃ S : free K, act (S:Rot E) x=y := by
  let L := (ℝ ∙ (x-y))ᗮ.reflection
  have h : pack L ∈ free K := by
    intro z hz
    rw [act_pack]
    exact reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_right.mpr
      (hz _ (K.sub_mem hx hy)))
  exact ⟨⟨_,h⟩,by change act (pack L) x=y; rw [act_pack];exact reflection_sub he⟩

lemma inverse_mem (R : free K) (hx : x ∈ K) : (act (R:Rot E)).symm x ∈ K := by
  rw [← act_inv]
  exact free_preserves (R⁻¹) hx

lemma axis_change (S : free K) (hx : x ∈ K) (y : K) :
    ⟪x,act (S:Rot E) y⟫=⟪(⟨(act (S:Rot E)).symm x,inverse_mem S hx⟩:K),y⟫ := by
  exact (View.dual (act (S:Rot E)) x y).symm

theorem free_coord (hx : x ∈ K) (hn : ‖x‖=1) (hu : u ∈ K) (hm : ‖u‖=1)
    (hd : finrank ℝ K=k+2) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ R : free K, f ⟪x,act (R:Rot E) u⟫ ∂law (free K)) =
      ∫⁻ z,f z ∂coords k := by
  let v : K := ⟨u,hu⟩
  let C (T : Rot K) (R : free K) := f ⟪x,act (R:Rot E) (act T v : K)⟫
  have hC : Measurable (Function.uncurry C) := by
    have h1 : Continuous (fun z : Rot K × free K => (act z.1 v : E)) :=
      continuous_subtype_val.comp ((cont_orbit v).comp continuous_fst)
    exact hf.comp (continuous_const.inner
      (cont_act (continuous_subtype_val.comp continuous_snd) h1)).measurable
  have hT (T : Rot K) : (∫⁻ R,C T R ∂law (free K))=
      ∫⁻ R : free K,f ⟪x,act (R:Rot E) u⟫ ∂law (free K) := by
    obtain ⟨S,hS⟩ := exchange hu (act T v).property
      (show ‖u‖=‖act T v‖ from ((act T).norm_map v).symm)
    unfold C
    simp_rw [← hS]
    exact lintegral_mul_right_eq_self (μ:=law (free K))
      (fun R : free K => f ⟪x,act (R:Rot E) u⟫) S
  have hR (R : free K) : (∫⁻ T, C T R ∂avg K)=∫⁻ z,f z ∂coords k := by
    let a : K := ⟨(act (R:Rot E)).symm x,inverse_mem R hx⟩
    have ha : ‖a‖=1 := ((act (R:Rot E)).symm.norm_map _).trans hn
    rw [← law_eq ha (show ‖v‖=1 from hm) hd,lintegral_map hf (axis_cont _ _).measurable]
    exact lintegral_congr (fun T => congrArg f (axis_change R hx _))
  have hs := lintegral_lintegral_swap (μ:=avg K) (ν:=law (free K)) hC.aemeasurable
  simpa only [hT,hR,lintegral_const,measure_univ,mul_one] using hs

end PL01.Family.Relative.OneQuery.Haar.Many
