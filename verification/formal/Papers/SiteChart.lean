import Papers.AllLegs
/-! Original sample coordinates and the lifted walls. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {Q : α → Prop} {x y : ℝ}
open scoped RealInnerProductSpace
open Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {X Y W : α → E}
open Interp Interp.Billiard
namespace Charts
variable {a l d s t w r : α → ℝ}
variable {P : α → Arena E ι}

variable {D : α → ι → Site E}

structure Samples (L : Logic) (R : Subring (α → ℝ)) (D : α → ι → Site E) : Prop where
  x : ∀ i, Vec L R (fun z => (D z i).x)
  val : ∀ i, Scalar L R (fun z => (D z i).val)
  g : ∀ i, Vec L R (fun z => (D z i).g)

namespace Samples
variable (H : Samples L R D)
include H

lemma comp (e : Over R S j) : Samples L S (fun z => D (j z)) :=
  ⟨fun i => (H.x i).comp e,fun i => (H.val i).comp e,fun i => (H.g i).comp e⟩
lemma base (i : ι) : Vec L R (fun z => (D z i).y) := (H.x i).sub (H.g i)

variable [FiniteDimensional ℝ E]
lemma rest (i : ι) : Scalar L R (fun z => (D z i).rest) :=
  (H.val i).sub (((H.g i).norm.pow 2).div .two)
lemma radius (h : Scalar L R a) (i : ι) : Scalar L R (fun z => (D z i).radius (a z)) :=
  ((Scalar.two.mul (H.rest i)).div h).sqrt
lemma test (h : Scalar L R l) (i : ι) (hx : Vec L R X) :
    Scalar L R (fun z => (D z i).test (l z) (X z)) := by
  have hv := hx.sub (H.base i)
  exact ((H.rest i).add ((H.g i).dot hv)).sub ((h.div .two).mul (hv.norm.pow 2))

end Samples

end Charts

end PL01.Family.RealSigns
