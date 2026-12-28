import Papers.PollenAverage
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield.Haven
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ξ ω R ν p r b : ℝ} {F : Smooth E} {f : Haven E q ε ξ ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

variable [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → Rule E}
open Relative

theorem integrated [IsProbabilityMeasure μ] (run : f.ModelAt δ F) (law : Precision δ ξ R ν)
    (hp : p=ε/(1+ε)) (hd : finrank ℝ E=(k+1)+2) (hk : finrank ℝ (side f.A)=k+2)
    (hP : Joint P) (g : guarantees p r μ P) :
    ENNReal.ofReal (baseCost q ε ξ) ≤ (ENNReal.ofReal r+4*allowance ν (k+1))+3*allowance ν k := by
  have hv := lintegral_mono (μ:=μ) (fun a => averaged run law (hP.regular a) hd hk)
  rw [lintegral_const,measure_univ,mul_one,
    lintegral_add_right _ measurable_const,lintegral_add_right _ measurable_const,
    lintegral_const,lintegral_const,measure_univ,mul_one,mul_one,
    lintegral_lintegral_swap (hP.loss F).aemeasurable] at hv
  have hn : ConvexPL p F := by rw [hp]; exact run.m
  have ht := lintegral_mono (μ:=Relative.OneQuery.Haar.avg E) (rotated g hn (f.start_at run).1)
  rw [lintegral_const,measure_univ,mul_one] at ht
  exact hv.trans (add_le_add (add_le_add ht le_rfl) le_rfl)

end PL01.Family.Coin.Trails.Arc.Shield.Haven
