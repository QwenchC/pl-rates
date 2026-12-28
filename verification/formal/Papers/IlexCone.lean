import Papers.IlexVariables
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped Classical RealInnerProductSpace
open Interp Module
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {L : Logic} {ι : Type} {l p u : ℝ} {f g : α → ℝ}

namespace Semidefinite

variable [Fintype ι] {M : α → Matrix ι ι ℝ}
lemma cone (h : ∀ i j,Scalar poly R (fun z => M z i j)) :
    Good poly R (fun z => (M z).PosSemidef) := by
  have he : Good poly R (fun z => ∀ i j,M z j i=M z i j) :=
    Good.every fun i => Good.every fun j => (h j i).eq (h i j)
  let test (z : α) (x : ι → ℝ) := 0≤∑ i,x i*∑ j,M z i j*x j
  have ht : Good poly R (fun z => ∀ x,test z x) := by
    apply every_vector
    intro β S j e X hx
    exact Scalar.zero.le (Scalar.sum
      (a:=fun z i => X z i*∑ k,M (j z) i k*X z k)
      (fun i => (hx i).mul (Scalar.sum (a:=fun z k => M (j z) i k*X z k)
        (fun k => ((h i k).comp e).mul (hx k)) _)) _)
  refine (he.both ht).iff fun z => ?_
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec,Matrix.IsHermitian.ext_iff,
    test,Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial]

structure Affine (ι : Type) where
  offset : ℝ
  coeff : ι → ℝ
  constant_ok : IsAlgebraic ℚ offset
  coeff_ok : ∀ i,IsAlgebraic ℚ (coeff i)

def Affine.read (A : Affine ι) (x : ι → ℝ) := A.offset+∑ i,A.coeff i*x i
def inherited (R : Subring (α → ℝ)) := Over Rates.numbers R (fun _ => ())

lemma inherited.base : inherited Rates.numbers := Over.id _
lemma inherited.more (h : inherited R) (e : Over R S j) : inherited S :=
  Over.comp h e
lemma inherited.grow (h : inherited R) : inherited (RealSigns.grow R) := h.more (.first _)

lemma Affine.definable {X : α → ι → ℝ} (A : Affine ι) (e : inherited R)
    (h : Vector R X) : Scalar poly R (fun z => A.read (X z)) :=
  ((Rates.number A.constant_ok).comp e).add
    (Scalar.sum (a:=fun z i => A.coeff i*X z i)
      (fun i => ((Rates.number (A.coeff_ok i)).comp e).mul (h i)) _)
end Semidefinite

end PL01.Family.RealSigns
