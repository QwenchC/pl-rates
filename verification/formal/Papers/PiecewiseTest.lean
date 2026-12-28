import Papers.AllSites
import Papers.UnscaledRelation
import Papers.BadRate
/-! For fixed rational scale different from one the whole data relation is semialgebraic. -/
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
variable {p b : ℝ} [FiniteDimensional ℝ E] [Fintype ι] [Nonempty ι]

def Describes (L : Logic) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ι : Type) (p l : ℝ) :=
  ∀ {α : Type} {R : Subring (α → ℝ)} [Full R] {D : α → ι → Site E},
    Samples L R D → Good L R (fun z => Fits p l (D z))

theorem rational {l : ℝ} (hp : 0<p) (hu : p<1) (hl : 0≤l) (hb : l<p)
    (hk : Rates.Accept (√((p-l)/(p*(1-l))))) : Describes poly E ι p l := by
  intro α R _ D hd
  have h0 := level_nn hl (hb.trans hu)
  have h1 := level_lt hb hu
  have h2 := level_pos hp hu
  rw [← gain_eq hp hu hb] at hk
  have he : level l≠0 := by
    intro e
    apply hk.2
    simp [Anchor.gain,e,h2.ne']
  have hr : Sector.RationalScale (Anchor.gain (level p) (level l)) :=
    ⟨sqrt_pos.mpr (div_pos (sub_pos.mpr h1) h2),hk.1⟩
  have h : Dial poly R (fun _ => level p) (fun _ => level l) :=
    ⟨.cst _,.cst _,fun _ => h0,fun _ => h1,.inr ⟨fun _ => he,_,hr,fun _ => rfl⟩⟩
  exact (hd.strict h).iff fun _ => (representation hp hu hl hb.le _).symm

end Charts

end PL01.Family.RealSigns
