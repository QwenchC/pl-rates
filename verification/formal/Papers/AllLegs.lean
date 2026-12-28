import Papers.OneLeg
/-! Uniform finite quantification of the complete binary description of any path. -/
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
lemma form (n : ℕ) (hs : Scalar L R s) (ht : Scalar L R t) (hx : Vec L R X) (hy : Vec L R Y) :
    Good L R (fun z => Interp.Billiard.Test.Form (P z) n (s z) (t z) (X z) (Y z)) := by
  induction n generalizing α with
  | zero =>
    simp only [Interp.Billiard.Test.Form]
    exact (hs.eq ht).both (H.still hs ht hx hy)
  | succ n ih =>
    simp only [Interp.Billiard.Test.Form]
    refine ((hs.eq ht).both (H.still hs ht hx hy)).either ?_
    apply Good.ex
    apply Good.ex
    apply Good.vex
    intro β S _ j e A ha
    apply Good.vex
    intro γ T _ k e' B hb
    have J := e.comp e'
    have u := (Scalar.snd L R).fst.comp J
    have v := (Scalar.snd L (grow R)).comp J
    have l := hs.fst.fst.comp J
    have r := ht.fst.fst.comp J
    have D := H.fst.fst.comp J
    have g := ha.comp e'
    exact (l.le u).both ((u.le v).both ((v.le r).both
      ((ih D l u (hx.fst.fst.comp J) g).both ((D.single u v g hb).both
      (ih D v r hb (hy.fst.fst.comp J))))))

lemma formula (n : ℕ) :
    Good L R (fun z => Interp.Billiard.Test.Formula (P z) n) := by
  unfold Interp.Billiard.Test.Formula
  apply Good.ex
  apply Good.ex
  apply Good.vex
  intro β S _ j e W hw
  have D := H.fst.fst.comp e
  have p := (Scalar.snd L R).fst.comp e
  have t := (Scalar.snd L (grow R)).comp e
  exact (Scalar.zero.le p).both ((p.le t).both ((t.le D.time).both
    ((D.still .zero p D.x D.x).both ((D.straight p t D.x hw).both
    (D.form n t D.time hw D.y)))))

omit [Finite ι] in
theorem trace [Fintype ι] : Good L R (fun z => ∃ X, (P z).Route X 0) := by
  simp only [finite_test,Arena.count]
  exact H.formula _

end Room

end Charts

end PL01.Family.RealSigns
