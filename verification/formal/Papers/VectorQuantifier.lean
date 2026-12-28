import Papers.PointCharts
/-! A vector quantifier abbreviates a finite sequence of scalar projections. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q : α → Prop} {x y : ℝ}
open scoped RealInnerProductSpace
open Module
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {X Y W : α → E}

def WithVec (L : Logic) (R : Subring (α → ℝ)) (A : α → E → Prop) :=
  ∀ {β : Type} {S : Subring (β → ℝ)} [Full S] {j : β → α},
    Over R S j → ∀ {Y : β → E}, Vec L S Y → Good L S (fun z => A (j z) (Y z))

lemma Good.limited (b : ι → E) (s : Finset ι) [Full R] {A : α → E → Prop} (h : WithVec L R A) :
    Good L R (fun z => ∃ y : ι → ℝ, A z (∑ i ∈ s, y i • b i)) := by
  induction s using Finset.induction_on generalizing α with
  | empty =>
    simpa using h (Over.id R) (Vec.cst 0)
  | insert i s hi ih =>
    let D (z : α × ℝ) (x : E) := A z.1 (z.2 • b i+x)
    have hd : WithVec L (grow R) D := by
      intro β S _ j e y k
      exact h ((Over.first R).comp e) (((Vec.cst (b i)).smul
        ((Scalar.snd L R).comp e)).add k)
    have he := ih hd
    apply (Good.ex (D:=fun z t => ∃ y : ι → ℝ, A z (t • b i + ∑ u∈s,y u • b u)) he).iff
    intro z
    simp only [Finset.sum_insert hi]
    constructor
    · rintro ⟨t,y,hy⟩
      refine ⟨Function.update y i t,?_⟩
      rw [Function.update_self,Finset.sum_congr (s₂:=s) rfl
        (g:=fun u => y u • b u) (fun u hu => ?_)]
      · exact hy
      rw [Function.update_of_ne (by rintro rfl;contradiction)]
    rintro ⟨y,hy⟩
    exact ⟨_,_,hy⟩

lemma Good.vex [Full R] [FiniteDimensional ℝ E] {A : α → E → Prop} (h : WithVec L R A) :
    Good L R (fun z => ∃ y, A z y) := by
  let b := stdOrthonormalBasis ℝ E
  apply (Good.limited b Finset.univ h).iff
  intro z
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,hy⟩
  rintro ⟨y,hy⟩
  exact ⟨fun i => (b.repr y) i,by rwa [b.sum_repr]⟩

end PL01.Family.RealSigns
