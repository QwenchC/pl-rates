import Papers.CypressClassify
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


abbrev Input (E : Type) (ι : Type) := ℝ × ℝ × (ι → Site E)
variable [FiniteDimensional ℝ E]

def parameters (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ι : Type) :=
  Subring.closure {f : Input E ι → ℝ | Atom (fun z => z.2.2) f ∨
      f=(fun z => z.1) ∨ f=(fun z => z.2.1)}

instance : Full (parameters E ι) where
  constants := fun x => Subring.subset_closure (Or.inl (.const x))

theorem subanalytic [Fintype ι] [Nonempty ι] :
    Restricted (parameters E ι) (fun z =>
      (0 < z.1 ∧ z.1 < 1 ∧ 0 ≤ z.2.1 ∧ z.2.1 ≤ z.1) ∧
      ∃ F : Smooth E, Realizes F z.1 z.2.1 (Set.range z.2.2)) := by
  let R := parameters E ι
  have hp : Scalar trig R (fun z => z.1) := .raw (Subring.subset_closure (Or.inr (.inl rfl)))
  have hl : Scalar trig R (fun z => z.2.1) := .raw (Subring.subset_closure (Or.inr (.inr rfl)))
  have hd : Samples trig R (fun z => z.2.2) :=
    samples _ fun _ h => Subring.subset_closure (Or.inl h)
  exact translated (Charts.subanalytic hp hl hd) (Over.id R)

end PL01.Family.RealSigns.Charts.Coordinates
