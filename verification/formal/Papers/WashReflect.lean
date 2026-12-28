import Papers.WashPair
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

def side (A : E) := (ℝ ∙ A)ᗮ

omit [FiniteDimensional ℝ E] in
lemma in_side : X ∈ side A ↔ ⟪A,X⟫=0 := mem_orthogonal_singleton_iff_inner_right
lemma keep (S : free (side A)) : act (S:Rot E) A=A :=
  free_fixed S (by rw [side,orthogonal_orthogonal];exact mem_span_singleton_self _)

lemma reflect (ha : ⟪J,A⟫=0) (hx : ⟪J,X⟫=0) (hg : ⟪J,G⟫=0) :
    ∃ L : Rot E, act L A=A ∧ act L X=X ∧ act L G=G ∧
      ∀ Y, ⟪J,Y⟫+⟪J,act L Y⟫=0 := by
  let S := (ℝ ∙ J)ᗮ.reflection
  have he (Y : E) (hy : ⟪J,Y⟫=0) : act (pack S) Y=Y := by
    rw [act_pack]
    exact reflection_mem_subspace_eq_self (mem_orthogonal_singleton_iff_inner_right.mpr hy)
  refine ⟨pack S,he _ ha,he _ hx,he _ hg,fun Y => ?_⟩
  have hh : S J= -J := reflection_mem_subspace_orthogonalComplement_eq_neg
    (by rw [orthogonal_orthogonal];exact mem_span_singleton_self _)
  have hi := S.inner_map_map J Y
  rw [hh,inner_neg_left] at hi
  rw [act_pack,←hi,neg_add_cancel]

lemma paired (run : f.ModelAt δ F) (law : Precision δ ε R ν)
    (hx : Thin f ν (across f.A X)) :
    ∃ L : Rot E, act L f.A=f.A ∧ act L X=X ∧ act L (F.g (δ • X))=F.g (δ • X) ∧
      ∀ Y, 2*ENNReal.ofReal (baseCost q ε) ≤ capCost F Y+capCost F (act L Y) := by
  obtain ⟨J,G,ha,h₁,h₂,he,hg⟩ := f.hidden_normal run law.toTolerance hx
  obtain ⟨L,hA,hX,hG,hs⟩ := reflect ha h₁ h₂
  exact ⟨L,hA,hX,hG,fun Y => pair_cost run law he hg (hs Y)⟩

end PL01.Family.Coin.Trails.Arc.Shield
