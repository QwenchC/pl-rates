import Papers.WashPair
open MeasureTheory Module Set Filter Real Submodule
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
open Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {q : Data} {δ ε ω R ν p r b : ℝ} {F : Smooth E} {f : Arena E q ε ω R}
variable {X Y A B J V G Z : E} {K H : Submodule ℝ E} {T S : Rot E} {n k d : ℕ}

abbrev Answer (E : Type) := ℝ × E
structure Rule (E : Type) where
  first : E
  follow : Answer E → E
  last : Answer E × Answer E → E
def seen (F : Smooth E) (X : E) (T : Rot E) : Answer E :=
  (F.f (act T X),(act T).symm (F.g (act T X)))
def proxy (δ ε R : ℝ) (A X : E) (T : Rot E) : Answer E :=
  mock δ ε R ((act T).symm A) (δ⁻¹ • X)
namespace Rule
variable (M : Rule E)
def secondPos (δ ε R : ℝ) (A : E) (T : Rot E) := M.follow (proxy δ ε R A M.first T)
def issued (F : Smooth E) (T : Rot E) (a : Answer E) :=
  act T (M.last (a,seen F (M.follow a) T))
def mockLoss (F : Smooth E) (δ ε R : ℝ) (A : E) (T : Rot E) :=
  capCost F (M.issued F T (proxy δ ε R A M.first T))
def trueLoss (F : Smooth E) (T : Rot E) :=
  ENNReal.ofReal (F.f (M.issued F T (seen F M.first T)))

def direct (F : Smooth E) : E :=
  let z := M.first
  let a := (F.f z,F.g z)
  let y := M.follow a
  M.last (a,(F.f y,F.g y))
def goal (F : Smooth E) := ENNReal.ofReal (F.f (M.direct F))
end Rule

lemma seen_fixed (hl : act S (act T X)=act T X)
    (hv : act S (F.g (act T X))=F.g (act T X)) :
    seen F X (S*T)=seen F X T := by
  rw [seen,seen,act_mul,hl]
  congr 1
  apply (act (S*T)).symm_apply_eq.mpr
  rw [act_mul,LinearIsometryEquiv.apply_symm_apply]
  exact hv.symm

lemma proxy_fixed (hl : act S A=A) (δ ε R : ℝ) (X : E) (T : Rot E) :
    proxy δ ε R A X (S*T)=proxy δ ε R A X T := by
  have he : (act (S*T)).symm A=(act T).symm A := by
    apply (act (S*T)).symm_apply_eq.mpr
    rw [act_mul,LinearIsometryEquiv.apply_symm_apply]
    exact hl.symm
  rw [proxy,proxy,he]

end PL01.Family.Coin.Trails.Arc.Shield
