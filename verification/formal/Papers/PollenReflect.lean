import Papers.PollenPair
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield.Haven
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ξ ω R ν p r b : ℝ} {F : Smooth E} {f : Haven E q ε ξ ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

lemma paired (run : f.ModelAt δ F) (law : Precision δ ξ R ν)
    (hx : Narrow f ν (across f.A X)) :
    ∃ L : Rot E, act L f.A=f.A ∧ act L X=X ∧ act L (F.g (δ • X))=F.g (δ • X) ∧
      ∀ Y, 2*ENNReal.ofReal (baseCost q ε ξ) ≤ capCost F Y+capCost F (act L Y) := by
  obtain ⟨J,G,ha,h₁,h₂,he,hg⟩ := f.hidden_normal run law.toTolerance hx
  obtain ⟨L,hA,hX,hG,hs⟩ := reflect ha h₁ h₂
  exact ⟨L,hA,hX,hG,fun Y => pair_cost run law he hg (hs Y)⟩

end PL01.Family.Coin.Trails.Arc.Shield.Haven
