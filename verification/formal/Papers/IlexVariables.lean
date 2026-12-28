import Papers.RateTranscendental
import Papers.PointCharts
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
/-- Coordinate representations with no extension of the constant field. -/
def Vector (R : Subring (α → ℝ)) (X : α → ι → ℝ) :=
  ∀ i,Scalar poly R (fun t => X t i)
def Formula (R : Subring (α → ℝ)) (P : α → (ι → ℝ) → Prop) : Prop :=
  ∀ {β : Type} {S : Subring (β → ℝ)} {j : β → α},
    Over R S j → ∀ {X : β → ι → ℝ}, Vector S X → Good poly S (fun z => P (j z) (X z))

lemma limited (s : Finset ι) {P : α → (ι → ℝ) → Prop} (h : Formula R P) :
    Good poly R (fun z => ∃ y : ι → ℝ, P z ((s : Set ι).indicator y)) := by
  induction s using Finset.induction_on generalizing α with
  | empty =>
    have he := h (Over.id R) (X:=fun _ _ => 0) (fun _ => Scalar.zero)
    simpa using he
  | insert i s hi ih =>
    let D (z : α × ℝ) (x : ι → ℝ) := P z.1 (Function.update x i z.2)
    have hd : Formula (grow R) D := by
      intro β S j e x hx
      apply h ((Over.first R).comp e)
      intro u
      by_cases hu : u=i
      · subst u
        simp only [Function.update_self]
        exact (Scalar.snd _ _).comp e
      simp only [Function.update_of_ne hu]
      exact hx u
    have he := ih hd
    apply (Good.ex (D:=fun z t => ∃ y : ι → ℝ, P z (Function.update ((s : Set ι).indicator y) i t)) he).iff
    intro z
    constructor
    · rintro ⟨t,y,hy⟩
      refine ⟨Function.update y i t,?_⟩
      have eq : ((↑(insert i s : Finset ι)): Set ι).indicator (Function.update y i t)=Function.update ((s : Set ι).indicator y) i t := by
        funext u
        by_cases hu : u=i
        · subst u; simp
        simp [Set.indicator,hu]
      rwa [eq]
    rintro ⟨y,hy⟩
    refine ⟨y i,y,?_⟩
    have eq : Function.update ((s : Set ι).indicator y) i (y i)=((↑(insert i s : Finset ι)): Set ι).indicator y := by
      funext u
      by_cases hu : u=i
      · subst u;simp
      simp [Set.indicator,hu]
    rwa [eq]

lemma project_vector [Fintype ι] {P : α → (ι → ℝ) → Prop} (h : Formula R P) :
    Good poly R (fun z => ∃ y,P z y) := by
  simpa using limited Finset.univ h

lemma every_vector [Fintype ι] {P : α → (ι → ℝ) → Prop} (h : Formula R P) :
    Good poly R (fun z => ∀ y,P z y) := by
  have he : Formula R (fun z y => ¬P z y) := fun {_ _ _} e {_} hx => (h e hx).neg
  exact (project_vector (R:=R) (P:=fun z y => ¬P z y) he).neg.iff fun _ => by simp
end Semidefinite

end PL01.Family.RealSigns
