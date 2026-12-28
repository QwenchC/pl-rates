import Papers.PollenTail
import Papers.PollenProxy
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield.Haven
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ξ ω R ν p r b : ℝ} {F : Smooth E} {f : Haven E q ε ξ ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

lemma match_loss (M : Rule E) (hd : 0<δ) (U : free (side f.A))
    (L : hold (side f.A) (question M δ ε R f.A T))
    (hA : act S f.A=f.A)
    (hX : act S (act (U:Rot E) (question M δ ε R f.A T))=
      act (U:Rot E) (question M δ ε R f.A T))
    (hG : act S (F.g (δ • act (U:Rot E) (question M δ ε R f.A T)))=
      F.g (δ • act (U:Rot E) (question M δ ε R f.A T))) :
    let P := (U:Rot E)*(L:Rot E)*T
    let a := proxy δ ε R f.A M.first P
    M.mockLoss F δ ε R f.A (S*P)=capCost F (act S (M.issued F P a)) := by
  let P := (U:Rot E)*(L:Rot E)*T
  have hx := anchored M hd U L
  have hh : seen F (M.secondPos δ ε R f.A P) (S*P)=seen F (M.secondPos δ ε R f.A P) P := by
    apply seen_fixed
    · unfold P; rw [hx,map_smul,hX]
    unfold P;rw [hx,hG]
  rw [Rule.secondPos] at hh
  dsimp only
  rw [Rule.mockLoss,proxy_fixed hA,Rule.issued,Rule.issued,act_mul]
  unfold P at hh
  rw [hh]

lemma match_condition (run : f.ModelAt δ F) (law : Precision δ ξ R ν)
    (M : Rule E) (T : Rot E) (U : free (side f.A))
    (ht : Narrow f ν (across f.A (act (U:Rot E) (question M δ ε R f.A T)))) :
    ∃ V : hold (side f.A) (question M δ ε R f.A T),
      ∀ L : hold (side f.A) (question M δ ε R f.A T),
      2*ENNReal.ofReal (baseCost q ε ξ) ≤
        M.mockLoss F δ ε R f.A ((U:Rot E)*(L:Rot E)*T)+
        M.mockLoss F δ ε R f.A ((U:Rot E)*((V*L : hold _ _):Rot E)*T) := by
  obtain ⟨S,hA,hX,hG,he⟩ := paired run law ht
  obtain ⟨V,hv⟩ := insert_flip U hA hX
  refine ⟨V,fun L => ?_⟩
  rw [Subgroup.coe_mul,←mul_assoc (U:Rot E) (V:Rot E),hv,
      mul_assoc S (U:Rot E),mul_assoc S,match_loss M run.dp U L hA hX hG]
  exact he _

end PL01.Family.Coin.Trails.Arc.Shield.Haven
