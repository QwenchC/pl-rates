import Papers.CypressRestricted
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


variable [FiniteDimensional ℝ E]
inductive Atom (D : α → ι → Site E) : (α → ℝ) → Prop
  | const (x : ℝ) : Atom D (fun _ => x)
  | pos (i : ι) (j : Fin (finrank ℝ E)) :
      Atom D (fun z => ⟪stdOrthonormalBasis ℝ E j,(D z i).x⟫)
  | grad (i : ι) (j : Fin (finrank ℝ E)) :
      Atom D (fun z => ⟪stdOrthonormalBasis ℝ E j,(D z i).g⟫)
  | val (i : ι) : Atom D (fun z => (D z i).val)

def generated (D : α → ι → Site E) := Subring.closure {f | Atom D f}
instance (D : α → ι → Site E) : Full (generated D) where
  constants := fun x => Subring.subset_closure (Atom.const (D:=D) x)

lemma coordinates [Full R] {X : α → E}
    (h : ∀ j, (fun z => ⟪stdOrthonormalBasis ℝ E j,X z⟫) ∈ R) :
    Vec L R X := by
  refine ⟨fun a => ?_⟩
  let B := stdOrthonormalBasis ℝ E
  have h₁ (i) : Scalar L R (fun z => ⟪a,B i⟫*⟪B i,X z⟫) :=
    (Scalar.cst _).mul (Scalar.raw (h i))
  exact (Scalar.sum (a:=fun z i => ⟪a,B i⟫*⟪B i,X z⟫) h₁ Finset.univ).congr
    fun z => B.sum_inner_mul_inner a (X z)

lemma samples [Full R] (D : α → ι → Site E)
    (h : ∀ f, Atom D f → f ∈ R) : Samples L R D :=
  ⟨fun i => coordinates (fun j => h _ (.pos i j)),fun i => .raw (h _ (.val i)),
    fun i => coordinates (fun j => h _ (.grad i j))⟩

def sampleRing (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (ι : Type) :=
  generated (fun z : ι → Site E => z)

lemma polynomial [Full R] {D : α → ι → Site E} (h : Samples L R D)
    {P : (ι → Site E) → ℝ} (hp : P ∈ sampleRing E ι) :
    Scalar L R (fun z => P (D z)) := by
  apply Subring.closure_induction (p:=fun f _ => Scalar L R (fun z => f (D z))) _ _ _ _ _ _ hp
  · intro f hf
    cases hf with
    | const x => exact .cst _
    | pos i j => exact (h.x i).test _
    | grad i j => exact (h.g i).test _
    | val i => exact h.val i
  · exact Scalar.zero
  · exact Scalar.one
  · exact fun _ _ _ _ a b => a.add b
  · exact fun _ _ a => a.neg
  · exact fun _ _ _ _ a b => a.mul b

end PL01.Family.RealSigns.Charts.Coordinates
