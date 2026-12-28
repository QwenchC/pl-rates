import Papers.WashAverage
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}
variable [MeasurableSpace E] [BorelSpace E]
variable {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}
variable {M : Rule E} {P : Ω → Rule E}

open Relative
def guarantees (p r : ℝ) (μ : Measure Ω) (P : Ω → Rule E) :=
  ∀ F : Smooth E, ConvexPL p F → F.f 0=1 →
    (∫⁻ a, (P a).goal F ∂μ) ≤ ENNReal.ofReal r
def allRisks (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (p : ℝ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (P : Ω → Rule E),
    IsProbabilityMeasure μ ∧ Joint P ∧ guarantees p r μ P}

def atomRisks (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (p : ℝ) (j : ℕ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ (M : Fin j → Rule E) (c : Fin j → ℝ),
    (∀ i,Regular (M i)) ∧ (∀ i,0 ≤ c i) ∧ ∑ i,c i=1 ∧
    ∀ F : Smooth E, ConvexPL p F → F.f 0=1 → ∑ i,c i*F.f ((M i).direct F) ≤ r}

omit [MeasurableSpace E] [BorelSpace E] in
lemma turn (h : ConvexPL p F) (T : Rot E) : ConvexPL p (View.model F 0 one_pos (act T)) := by
  let G := View.model F 0 one_pos (act T)
  have hg (x : E) : G.f x=F.f (act T x) := by simp [G,View.model,View.point]
  have hr : range G.f=range F.f := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,(hg x).symm⟩
    rintro ⟨x,rfl⟩
    exact ⟨(act T).symm x,by rw [hg,LinearIsometryEquiv.apply_symm_apply]⟩
  change ConvexPL p G
  refine ⟨fun u v => View.support one_pos (act T) _ _ _ (h.1 _ _),?_,hr.symm ▸ h.2.2⟩
  intro x
  have he : G.g x=(act T).symm (F.g (act T x)) := by simp [G,View.model,View.point]
  rw [he,hg,LinearIsometryEquiv.norm_map]
  exact h.2.1 _

omit [MeasurableSpace E] [BorelSpace E] in
theorem rotated (g : guarantees p r μ P) (h : ConvexPL p F) (h₀ : F.f 0=1)
    (T : Rot E) : (∫⁻ a,(P a).trueLoss F T ∂μ) ≤ ENNReal.ofReal r := by
  let G := View.model F 0 one_pos (act T)
  have hg (x : E) : G.f x=F.f (act T x) := by simp [G,View.model,View.point]
  have he (x : E) : G.g x=(act T).symm (F.g (act T x)) := by simp [G,View.model,View.point]
  have hv : ConvexPL p G := turn h T
  have hh := g G hv (by rw [hg,map_zero,h₀])
  simpa only [Rule.goal,Rule.direct,hg,he,Rule.trueLoss,Rule.issued,seen] using hh

theorem integrated [IsProbabilityMeasure μ] (run : f.ModelAt δ F) (law : Precision δ ε R ν)
    (hp : p=ε/(1+ε)) (hd : finrank ℝ E=(k+1)+2) (hk : finrank ℝ (side f.A)=k+2)
    (hP : Joint P) (g : guarantees p r μ P) :
    ENNReal.ofReal (baseCost q ε) ≤ (ENNReal.ofReal r+4*allowance ν (k+1))+3*allowance ν k := by
  have hv := lintegral_mono (μ:=μ) (fun a => averaged run law (hP.regular a) hd hk)
  rw [lintegral_const,measure_univ,mul_one,
    lintegral_add_right _ measurable_const,lintegral_add_right _ measurable_const,
    lintegral_const,lintegral_const,measure_univ,mul_one,mul_one,
    lintegral_lintegral_swap (hP.loss F).aemeasurable] at hv
  have hn : ConvexPL p F := by rw [hp]; exact run.m
  have ht := lintegral_mono (μ:=Relative.OneQuery.Haar.avg E) (rotated g hn (f.start_at run).1)
  rw [lintegral_const,measure_univ,mul_one] at ht
  exact hv.trans (add_le_add (add_le_add ht le_rfl) le_rfl)

end PL01.Family.Coin.Trails.Arc.Shield
