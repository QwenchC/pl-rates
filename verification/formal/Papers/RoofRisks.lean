import Papers.RoofChoice
import Papers.FiniteValue
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

open Coin.Trails.Arc.Shield Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
open MeasureTheory
open scoped ENNReal
variable {T : Rot E} {G F : Smooth E} {A₀ : Alg E} {N : ℕ}

variable [MeasurableSpace E] [BorelSpace E]
variable {Ω Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Δ] {μ : Measure Ω}
variable {U : Ω → Alg E}

def wins (p r : ℝ) (N : ℕ) (μ : Measure Ω) (U : Ω → Alg E) :=
  ∀ F : Smooth E, Coin.ConvexPL p F → F.f 0=1 →
    (∫⁻ a, ENNReal.ofReal (F.f (query F (U a) N)) ∂μ) ≤ ENNReal.ofReal r

def risks (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    (p : ℝ) (N : ℕ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (U : Ω → Alg E),
    IsProbabilityMeasure μ ∧ JointAt U N ∧ wins p r N μ U}

def random (p : ℝ) (N : ℕ) :=
  sSup (Set.range fun d : ℕ => sInf (risks (Coin.Finite.Space d) p N))

omit [MeasurableSpace E] [BorelSpace E] in
lemma wins.turn (g : wins p r N μ U) (h : Coin.ConvexPL p F) (h₀ : F.f 0=1) (T : Rot E) :
    (∫⁻ a,hitCost F (U a) N T ∂μ) ≤ ENNReal.ofReal r := by
  have hg (x : E) : (rotate F T).f x=F.f (act T x) := by
    simp [rotate,Relative.View.model,Relative.View.point]
  have hv : Coin.ConvexPL p (rotate F T) := Coin.Trails.Arc.Shield.turn h T
  have hh := g (rotate F T) hv (by rw [hg,map_zero,h₀])
  simpa only [hitCost,issued,hg] using hh

theorem Hard.lower (h : Hard E N d p r ν) (ht : t ∈ risks E p N) :
    ENNReal.ofReal r ≤ ENNReal.ofReal t+count (N+1)*allowance ν d := by
  obtain ⟨F,hp,h0,h⟩ := h
  obtain ⟨_,Ω,m,μ,U,hμ,hu,hg⟩ := ht
  have hv := lintegral_mono (μ:=μ) (fun a => h _ (hu.fix a))
  rw [lintegral_const,measure_univ,mul_one,lintegral_add_right _ measurable_const,
    lintegral_const,measure_univ,mul_one,lintegral_lintegral_swap (hu.cost F).aemeasurable] at hv
  have hs := lintegral_mono (μ:=Relative.OneQuery.Haar.avg E) (hg.turn hp h0)
  rw [lintegral_const,measure_univ,mul_one] at hs
  exact hv.trans (add_le_add hs le_rfl)

end PL01.Family.Oracle.Ill.Roof
