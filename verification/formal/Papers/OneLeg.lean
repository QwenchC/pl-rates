import Papers.RoomFormula
/-! Continuous legs, with all vector parameters quantified in the original finite dimension. -/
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

open Interp.Billiard.Test
namespace Room
variable (H : Room L R P)
include H

variable [Full R] [FiniteDimensional ℝ E] [Finite ι]

lemma still (hs : Scalar L R s) (ht : Scalar L R t) (hx : Vec L R X) (hy : Vec L R Y) :
    Good L R (fun z => Check (P z) (s z) (t z) (X z) (Y z) (constant (X z))) :=
  H.check hs ht hx hy fun {_ _ _ _} e {_} _ => hx.comp e

lemma straight (hs : Scalar L R s) (ht : Scalar L R t) (hx : Vec L R X) (hy : Vec L R Y) :
    Good L R (fun z => Straight (P z) (s z) (t z) (X z) (Y z)) := by
  unfold Straight
  refine ((hs.eq ht).both (H.still hs ht hx hy)).either ?_
  apply Good.vex
  intro β S _ j e W hw
  refine (hw.norm.eq .one).both ((H.comp e).check (hs.comp e) (ht.comp e)
    (hx.comp e) (hy.comp e) ?_)
  intro γ T _ k ak u hu
  exact (hx.comp (e.comp ak)).add ((hw.comp ak).smul (hu.sub (hs.comp (e.comp ak))))

lemma single (hs : Scalar L R s) (ht : Scalar L R t) (hx : Vec L R X) (hy : Vec L R Y) :
    Good L R (fun z => Single (P z) (s z) (t z) (X z) (Y z)) := by
  unfold Single
  refine (H.straight hs ht hx hy).either ?_
  apply Good.ex
  let d := Scalar.snd L R
  let a := H.dial.base.fst
  let l := H.dial.bend.fst
  refine (Scalar.zero.lt d).both ((((a.mul (a.sub l)).mul (ht.fst.pow 2)).le d).both ?_)
  apply Good.vex
  intro β S _ j e W hw
  apply Good.vex
  intro γ T _ k e' V hv
  let J := e.comp e'
  refine (ortho (hw.comp e') hv).both ((H.fst.comp J).check (hs.fst.comp J)
    (ht.fst.comp J) (hx.fst.comp J) (hy.fst.comp J) ?_)
  intro δ U _ i g v hu
  have hD := H.fst.dial.comp (J.comp g)
  have hd := d.comp (J.comp g)
  have he := hw.comp (e'.comp g)
  have hf := hv.comp g
  have h₁ := hD.bow hd hu he hf
  have h₂ := hD.bow hd (hs.fst.comp (J.comp g)) he hf
  exact (hx.fst.comp (J.comp g)).add (h₁.sub h₂)

end Room

end Charts

end PL01.Family.RealSigns
