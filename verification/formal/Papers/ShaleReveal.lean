import Papers.ShaleExperiment
open Real Set Filter MeasureTheory Module Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame.Hidden
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many _root_.PL01.Family.Lift
variable {i j l n k d : ℕ} {p b c t r s h ε δ γ α τ ν : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K H L : Submodule ℝ E} {x y z w u v : E} {G : Smooth E}
variable {F : Smooth Base} {A B : Base} {J : Base →ₗᵢ[ℝ] E}
open Trails.Arc.Shield

variable {f : Rot E → ℝ≥0∞} {a c₀ : ℝ≥0∞}

lemma reveal_step (J : Base →ₗᵢ[ℝ] E) (hν : 0<ν) (ha : a≤1) (hf : Measurable f)
    (T : Rot E) (K : Submodule ℝ E) (x : E) (hd : finrank ℝ K=k+2)
    (h : ∀ R : free K, narrow J ν (K.starProjection (act (R:Rot E) x)) →
      ∃ L : Submodule ℝ E,L≤K ∧ act (R:Rot E) x∈Lᗮ ∧
      ∀ U : hold K x, a≤ meanFree L f ((R:Rot E)*U*T)+c₀) :
    a≤ meanFree K f T+c₀+4*allowance (ν/2) k := by
  let g := fun S => f S+c₀
  have hg : Measurable g := hf.add measurable_const
  have h₁ (R : free K) : a≤beforeQuery K x g T R+
      bill J K ν (act (R:Rot E) (K.starProjection x)) := by
    by_cases hn : narrow J ν (K.starProjection (act (R:Rot E) x))
    · obtain ⟨L,hL,he,hw⟩ := h R hn
      refine le_trans ?_ le_self_add
      apply remaining R hL he hg
      intro U
      unfold meanFree g
      rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
      exact hw U
    rw [←comm_proj]
    exact (ha.trans (bill_le (proj_mem _ _) hν hn)).trans le_add_self
  have hh := lintegral_mono (μ:=Relative.OneQuery.Haar.law (free K)) h₁
  rw [lintegral_const,measure_univ,mul_one,lintegral_add_right _ (measurable_bill J K ν _),
    insert_hold _ _ hg] at hh
  unfold meanFree g at hh
  rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one] at hh
  exact hh.trans (add_le_add le_rfl (bill_mean J (proj_mem _ _) hd ν))

lemma unconditional_plus (hf : Measurable f) (h : ∀ T : Rot E,a≤ meanFree ⊤ f T+c₀) :
    a≤(∫⁻ T,f T ∂(Relative.OneQuery.Haar.avg E))+c₀ := by
  have hv := unconditional (f:=fun S => f S+c₀) (b₀:=a) (hf.add measurable_const) (by
    intro T
    unfold meanFree
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one]
    exact h T)
  rwa [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one] at hv

end PL01.Family.Coin.Noise.OracleGame.Hidden
