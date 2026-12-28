import Papers.WashConditional
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

lemma integrate_free (K : Submodule ℝ E) {g : Rot E → ℝ≥0∞} {a b : ℝ≥0∞}
    (hg : Measurable g) (h : ∀ T : Rot E, b ≤ meanFree K g T + a) :
    b ≤ (∫⁻ T, g T ∂(Relative.OneQuery.Haar.avg E))+a := by
  have hm : Measurable (Function.uncurry (fun T : Rot E =>
      fun U : free K => g ((U:Rot E)*T))) :=
    hg.comp ((measurable_subtype_coe.comp measurable_snd).mul measurable_fst)
  have hh := lintegral_mono (μ:=Relative.OneQuery.Haar.avg E) h
  unfold meanFree at hh
  rw [lintegral_const,measure_univ,mul_one,lintegral_add_right _ measurable_const,
    lintegral_const,measure_univ,mul_one,lintegral_lintegral_swap hm.aemeasurable] at hh
  simpa only [lintegral_mul_left_eq_self,lintegral_const,measure_univ,mul_one] using hh

lemma mock_le (run : f.ModelAt δ F) (law : Precision δ ε R ν)
    (M : Rule E) (T : Rot E) :
    M.mockLoss F δ ε R f.A T ≤ M.trueLoss F T+
      allFee f ν (act T (δ⁻¹ • M.first)) := by
  by_cases hr : Tiny ν f.A (act T (δ⁻¹ • M.first)) ∧ Thin f ν (act T (δ⁻¹ • M.first))
  · rw [Rule.mockLoss,←agree run law.toTolerance hr.1 hr.2]
    exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans le_self_add
  exact (cost_bound F _).trans ((all_cost law.pos hr).trans le_add_self)

variable [MeasurableSpace E] [BorelSpace E]
variable {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}
variable {M : Rule E} {P : Ω → Rule E}

theorem averaged (run : f.ModelAt δ F) (law : Precision δ ε R ν)
    (hM : Regular M) (hd : finrank ℝ E=(k+1)+2) (hk : finrank ℝ (side f.A)=k+2) :
    ENNReal.ofReal (baseCost q ε) ≤
      ((∫⁻ T, M.trueLoss F T ∂(Relative.OneQuery.Haar.avg E))+4*allowance ν (k+1))+3*allowance ν k := by
  have hb := integrate_free _ (hM.mock _ _ _ _ _) (expected_question run law hM hk)
  have hx := lintegral_mono (μ:=Relative.OneQuery.Haar.avg E) (mock_le run law M)
  rw [lintegral_add_left (hM.loss _)] at hx
  exact hb.trans (add_le_add (hx.trans (add_le_add le_rfl (total_all f ν _ hd))) le_rfl)

end PL01.Family.Coin.Trails.Arc.Shield
