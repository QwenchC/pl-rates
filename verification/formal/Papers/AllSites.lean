import Papers.SiteChart
import Papers.PriceRoom
/-! A quantified description of all site constraints in the strict-curvature case. -/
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

namespace Samples
variable (H : Samples L R D)
include H

variable [Full R] [FiniteDimensional ℝ E]
lemma room (h : Dial L R a l) (i : ι) (hx : Vec L R X) :
    Room L R (fun z => make (a z) (l z) (h.hl z) (h.ha z) (D z) i (X z)) := by
  have hr := H.radius h.base i
  exact ⟨h,Scalar.branch (Scalar.zero.lt hr) hr .one,hx,H.base i,
    fun j => (H.g j).sub ((H.base j).smul h.bend),
    fun j => H.test h.bend.neg j (.cst 0)⟩

variable [Fintype ι]
lemma one_site (h : Dial L R a l) (i : ι) (hx : Vec L R X) :
    Good L R (fun z => Go (a z) (l z) (D z) i (X z)) := by
  have hr := H.radius h.base i
  have hc := Good.every (A:=fun z j => (D z j).test (-l z) (X z)≤0)
    (L:=L) (R:=R) (fun j => (H.test h.bend.neg j hx).le .zero)
  have he := ((hr.eq .zero).both ((hx.eq (H.base i)).both hc)).either
    ((Scalar.zero.lt hr).both (H.room h i hx).trace)
  exact he.iff fun z => (make_go (h.hl z) (h.ha z) (D z) i (X z)).symm

theorem strict (h : Dial L R a l) : Good L R (fun z => Free (a z) (l z) (D z)) := by
  unfold Free
  refine (Good.every (fun i => Scalar.zero.le (H.rest i))).both ?_
  apply Good.vex
  intro β S _ j e Y hy
  apply Good.every
  intro i
  apply Good.vex
  intro γ T _ k q X hx
  have he := e.comp q
  exact ((Scalar.zero.lt (h.bend.comp he)).implies (hx.eq (hy.comp q))).both
    ((H.comp he).one_site (h.comp he) i hx)

end Samples

end Charts

end PL01.Family.RealSigns
