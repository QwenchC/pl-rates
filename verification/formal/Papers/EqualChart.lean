import Papers.AllSites
import Papers.EqualWalk
/-! Uniform membership at equal curvature uses no trigonometric constants. -/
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

variable [Full R] [FiniteDimensional ℝ E] [Finite ι]
theorem ends (h : Scalar L R a) : Good L R (fun z => Ends (a z) (D z)) := by
  unfold Ends
  refine (Good.every (fun i => Scalar.zero.le (H.rest i))).both ?_
  apply Good.vex
  intro β S _ j e Y hy
  apply Good.every
  intro i
  have ha := h.comp e
  have he := H.comp e
  have hv := he.base i
  refine ((hv.sub hy).norm.le (he.radius ha i)).both ?_
  apply Good.every
  intro k
  exact ((he.test ha.neg k hy).le .zero).both ((he.test ha.neg k hv).le (he.rest i))

end Samples

end Charts

end PL01.Family.RealSigns
