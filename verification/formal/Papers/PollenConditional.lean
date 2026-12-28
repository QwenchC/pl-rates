import Papers.PollenMatch
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield.Haven
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ξ ω R ν p r b : ℝ} {F : Smooth E} {f : Haven E q ε ξ ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

variable [MeasurableSpace E] [BorelSpace E]
variable {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}
variable {M : Rule E} {P : Ω → Rule E}

lemma expected_hold (run : f.ModelAt δ F) (law : Precision δ ξ R ν)
    (hM : Regular M) (T : Rot E) (U : free (side f.A)) :
    ENNReal.ofReal (baseCost q ε ξ) ≤
      beforeQuery (side f.A) (question M δ ε R f.A T) (M.mockLoss F δ ε R f.A) T U+
      past f ν (act (U:Rot E) (across f.A (question M δ ε R f.A T))) := by
  let X := question M δ ε R f.A T
  by_cases ht : Narrow f ν (across f.A (act (U:Rot E) X))
  · obtain ⟨V,hv⟩ := match_condition run law M T U ht
    have hh : Measurable (fun L : hold (side f.A) X =>
        M.mockLoss F δ ε R f.A ((U:Rot E)*(L:Rot E)*T)) :=
      (hM.mock F δ ε R f.A).comp ((measurable_const.mul measurable_subtype_coe).mul_const T)
    apply le_trans _ le_self_add
    rw [←add_zero (beforeQuery _ _ _ _ _)]
    apply average_pair hh V
    intro L
    simpa only [mul_zero,add_zero] using hv L
  have he : ¬Narrow f ν (act (U:Rot E) (across f.A X)) := by
    rw [←across_map,keep]
    exact ht
  have hl : ENNReal.ofReal (baseCost q ε ξ) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr ((sub_le_self _ (sq_nonneg _)).trans f.price_le)
  exact (hl.trans ((by norm_num : (1:ℝ≥0∞) ≤ 2).trans (extra_cost law.pos he))).trans le_add_self

lemma expected_question (run : f.ModelAt δ F) (law : Precision δ ξ R ν)
    (hM : Regular M) (hd : finrank ℝ (side f.A)=k+2) (T : Rot E) :
    ENNReal.ofReal (baseCost q ε ξ) ≤ meanFree (side f.A) (M.mockLoss F δ ε R f.A) T+
      3*allowance ν k := by
  have hx := lintegral_mono (μ:=Relative.OneQuery.Haar.law (free (side f.A))) (expected_hold run law hM T)
  have he : Measurable (fun U : free (side f.A) =>
      past f ν (act (U:Rot E) (across f.A (question M δ ε R f.A T)))) :=
    (past_meas f ν _).comp measurable_subtype_coe
  rw [lintegral_const,measure_univ,mul_one,lintegral_add_right _ he,
      insert_hold _ _ (hM.mock _ _ _ _ _)] at hx
  exact hx.trans (add_le_add le_rfl (total_past f ν _ hd))

end PL01.Family.Coin.Trails.Arc.Shield.Haven
