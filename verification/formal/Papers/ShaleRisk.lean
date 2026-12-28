import Papers.ShaleFirst
open Real Set Filter MeasureTheory Module Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Hidden
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many _root_.PL01.Family.Lift
variable {i j l n k d : ℕ} {p b c t r s ε δ γ α τ ν : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K H L : Submodule ℝ E} {x y z w u v : E} {G : Smooth E}
variable {F : Smooth Base} {A B : Base} {J : Base →ₗᵢ[ℝ] E}
open Trails.Arc.Shield

namespace Design
variable (D : Design E p ε r) {T S : Rot E}
variable [MeasurableSpace E] [BorelSpace E]
  {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ] {μ : Measure Ω}

variable (hv : PL01.Family.Valid p 0) (h : Room ε δ ν)
    (hc : ∀ n≥k,allowance (ν/2) n≤ENNReal.ofReal (ν^2/7))
    (hd : finrank ℝ E=k+4)
include hv h hc hd

include D in
lemma seed_bound [IsProbabilityMeasure μ] (P : Tree E Ω 2)
    (he : certificate μ P p 0 δ t) :
    ENNReal.ofReal (r-48*ν)≤
      ENNReal.ofReal t+4*ENNReal.ofReal (ν^2/7)+4*ENNReal.ofReal (ν^2/7) := by
  have hm : Measurable (Function.uncurry (fun a T => D.cost δ P a false T)) :=
    D.cost_meas δ P measurable_snd measurable_fst measurable_const
  have h₀ := lintegral_mono (μ:=μ) (D.first_cost hv h hc hd P)
  rw [lintegral_const,measure_univ,mul_one,
    lintegral_add_right _ measurable_const,lintegral_add_right _ measurable_const,
    lintegral_const,lintegral_const,measure_univ,mul_one,mul_one,
    lintegral_lintegral_swap hm.aemeasurable] at h₀
  have h₁ (T : Rot E) : ∫⁻ a,D.cost δ P a false T ∂μ ≤ ENNReal.ofReal t :=
    he (D.rotated T) (D.adm hv T) (D.initial T) Bool inferInstance (D.strategy δ T)
      (D.permits h.delta T) false
  have hh := lintegral_mono (μ:=μE E) h₁
  rw [lintegral_const,measure_univ,mul_one] at hh
  exact h₀.trans (add_le_add (add_le_add hh le_rfl)
    (mul_le_mul_right (hc (k+2) (by omega)) _))

include D in
lemma dim_bound : r-50*ν≤Many.minimax E 2 p 0 δ := by
  apply below
  rintro t ⟨ht,Ω,m,μ,P,hμ,hP⟩
  have hs := D.seed_bound hv h hc hd P hP
  have h₀ : (0:ℝ)≤4*(ν^2/7) := by positivity
  rw [←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),
    ←ENNReal.ofReal_add ht h₀,←ENNReal.ofReal_add (add_nonneg ht h₀) h₀,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left h.cut h.n.le,h.n]
end Design

end PL01.Family.Coin.Noise.OracleGame.Hidden
