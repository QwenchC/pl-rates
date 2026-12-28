import Papers.WashTail
import Papers.WashProxy
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

lemma free_iff (S : Rot E) (A : E) : S ∈ free (side A) ↔ act S A=A := by
  constructor
  · intro h
    exact keep (⟨S,h⟩ : free (side A))
  intro h X hx
  rw [side,orthogonal_orthogonal] at hx
  obtain ⟨r,rfl⟩ := mem_span_singleton.mp hx
  rw [map_smul,h]

lemma insert_flip (U : free (side A)) (h₁ : act S A=A) (h₂ : act S (act (U:Rot E) X)=act (U:Rot E) X) :
    ∃ L : hold (side A) X, (U:Rot E)*(L:Rot E)=S*U := by
  let L := (U:Rot E)⁻¹*S*U
  have hr : (U:Rot E)*(L:Rot E)=S*U := by unfold L;group
  have hx : L ∈ fix X := by
    change act L X=X
    apply (act (U:Rot E)).injective
    rw [←act_mul,hr,act_mul,h₂]
  have hn := (free_iff S A).mpr h₁
  have ha : L ∈ free (side A) := Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.inv_mem _ U.property) hn) U.property
  exact ⟨⟨L,ha,hx⟩,hr⟩

def question (M : Rule E) (δ ε R : ℝ) (A : E) (T : Rot E) :=
  act T (δ⁻¹ • M.secondPos δ ε R A T)

lemma anchored (M : Rule E) (hd : 0<δ) (U : free (side A))
    (L : hold (side A) (question M δ ε R A T)) :
    act ((U:Rot E)*(L:Rot E)*T) (M.secondPos δ ε R A ((U:Rot E)*(L:Rot E)*T))=
    δ • act (U:Rot E) (question M δ ε R A T) := by
  have hA : act ((U:Rot E)*(L:Rot E)) A=A :=
    (free_iff _ A).mp ((free (side A)).mul_mem U.property L.property.1)
  rw [Rule.secondPos,proxy_fixed hA]
  change act ((U:Rot E)*(L:Rot E)*T) (M.secondPos δ ε R A T)=_
  have he : act T (M.secondPos δ ε R A T)=δ • question M δ ε R A T := by
    rw [question,←map_smul,smul_inv_smul₀ hd.ne']
  rw [act_mul,he,map_smul,act_mul,holds]

end PL01.Family.Coin.Trails.Arc.Shield
