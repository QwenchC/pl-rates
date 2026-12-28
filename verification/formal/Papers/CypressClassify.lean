import Papers.CypressRing
import Papers.DefinableMaximum
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Charts.Coordinates
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Module Interp
open scoped RealInnerProductSpace Classical
variable {α β : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)}
  {P : α → Prop} {f g : α → ℝ} {j : β → α} {L : Logic}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type}


lemma discrete (h : Scalar poly R f) : DiscreteTest R (fun z => tint (f z)) := by
  have he : ∀ᶠ v in twins R, (f v.1=0)=(f v.2=0) := h.eq .zero
  have hp : ∀ᶠ v in twins R, (0 < f v.1)=(0 < f v.2) := Scalar.zero.lt h
  filter_upwards [he,hp] with v he hp
  simp only [tint,he,hp]

lemma pullback (h : DiscreteTest R P) (hp : ∀ f ∈ R, Scalar poly S (fun z => f (j z))) :
    DiscreteTest S (fun z => P (j z)) := by
  obtain ⟨F,hF⟩ := tests.mp h
  have hh : ∀ᶠ v in twins S,∀ f ∈ F,tint (f.val (j v.1))=tint (f.val (j v.2)) :=
    (Filter.eventually_all_finset F).mpr fun f _ => discrete (hp _ f.2)
  exact hh.mono fun v hv => hF _ _ hv

variable [FiniteDimensional ℝ E]

lemma coordinate_test (p l : ℝ) :
    DiscreteTest (sampleRing E ι) (Fits p l) ↔ Describes poly E ι p l := by
  constructor
  · intro h β S _ D hd
    exact pullback (j:=D) h fun _ h₁ => polynomial hd h₁
  intro h
  let D := fun z : ι → Site E => z
  have he : Full (sampleRing E ι) := by unfold sampleRing;infer_instance
  exact h (R:=sampleRing E ι) (samples D fun _ e => Subring.subset_closure e)

theorem sign_criterion [Fintype ι] {p l : ℝ}
    (hp : 0 < p) (hu : p < 1) (hl : 0 ≤ l) (hb : l < p)
    (hd : 2 ≤ finrank ℝ E) (hn : 2 ≤ Fintype.card ι) :
    (∃ F : Finset (sampleRing E ι),∀ X Y, sees F X Y → Fits p l X=Fits p l Y) ↔
      Rates.Accept (√((p-l)/(p*(1-l)))) := by
  rw [←tests,coordinate_test,classification hp hu hl hb hd hn]

end PL01.Family.RealSigns.Charts.Coordinates
