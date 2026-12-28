import Papers.StrokeChart
/-! Turn universal checks of a timed leg into formulas with scalar clock variables. -/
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

structure Room (L : Logic) (R : Subring (α → ℝ)) (P : α → Arena E ι) : Prop where
  dial : Dial L R (fun z => (P z).a) (fun z => (P z).l)
  time : Scalar L R (fun z => (P z).T)
  x : Vec L R (fun z => (P z).x)
  y : Vec L R (fun z => (P z).y)
  c : ∀ i, Vec L R (fun z => (P z).c i)
  d : ∀ i, Scalar L R (fun z => (P z).d i)

def FamilyPath (L : Logic) (R : Subring (α → ℝ)) (G : α → ℝ → E) : Prop :=
  ∀ {β : Type} {S : Subring (β → ℝ)} [Full S] {j : β → α}, Over R S j →
    ∀ {t : β → ℝ}, Scalar L S t → Vec L S (fun z => G (j z) (t z))

open Interp.Billiard.Test
namespace Room
variable (H : Room L R P)
include H

lemma comp (e : Over R S j) : Room L S (fun z => P (j z)) :=
  ⟨H.dial.comp e,H.time.comp e,H.x.comp e,H.y.comp e,
    fun i => (H.c i).comp e,fun i => (H.d i).comp e⟩

lemma fst : Room L (grow R) (fun z => P z.1) := H.comp (.first R)

variable [FiniteDimensional ℝ E]

lemma cost (i : ι) (ht : Scalar L R t) (hx : Vec L R X) :
    Scalar L R (fun z => (P z).slack i (t z) (X z)) :=
  ((((H.dial.bend.div .two).mul (hx.norm.pow 2)).add ((H.c i).dot hx)).add
    (H.d i)).sub ((H.dial.base.mul (ht.pow 2)).div .two)

lemma check [Full R] [Finite ι] (hs : Scalar L R s) (ht : Scalar L R t)
    (hx : Vec L R X) (hy : Vec L R Y) {G : α → ℝ → E} (hg : FamilyPath L R G) :
    Good L R (fun z => Check (P z) (s z) (t z) (X z) (Y z) (G z)) := by
  unfold Check
  refine ((hg (Over.id R) hs).eq hx).both (((hg (Over.id R) ht).eq hy).both (Good.both ?_ ?_))
  · apply Good.every
    intro i
    apply Good.all
    let q := Scalar.snd L R
    exact ((hs.fst.le q).both (q.le ht.fst)).implies
      ((H.fst.cost i q (hg (.first R) q)).le .zero)
  apply Good.all
  apply Good.all
  let u := (Scalar.snd L R).fst
  let v := Scalar.snd L (grow R)
  let j := (Over.first R).comp (Over.first (grow R))
  exact (hs.fst.fst.le u).implies ((u.le v).implies ((v.le ht.fst.fst).implies
    (((hg j v).sub (hg j u)).norm.le (v.sub u))))

end Room

end Charts

end PL01.Family.RealSigns
