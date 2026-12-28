import Papers.IlexCone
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

def Described (s : Set ℝ) :=
  ∀ {α : Type} {R : Subring (α → ℝ)},inherited R →
    ∀ {f : α → ℝ}, Scalar poly R f → Good poly R (fun z => f z∈s)

variable {s : Set ℝ}
lemma upper (h : Described s) : Described (upperBounds s) := by
  intro α R e f hf
  let P (x : α) (v : ℝ) := v∈s → v≤f x
  have hs := Scalar.snd poly R
  refine (Good.all (D:=P) ((h e.grow hs).implies (hs.le hf.fst))).iff fun z => ?_
  exact ⟨fun H _ => H _,fun H _ hm => H hm⟩

lemma lower (h : Described s) : Described (lowerBounds s) := by
  intro α R e f hf
  let P (x : α) (v : ℝ) := v∈s → f x≤v
  have hs := Scalar.snd poly R
  refine (Good.all (D:=P) ((h e.grow hs).implies (hf.fst.le hs))).iff fun z => ?_
  exact ⟨fun H _ => H _,fun H _ hm => H hm⟩

theorem algebraic_sup (h : Described s) (hu : IsLUB s u) : IsAlgebraic ℚ u := by
  have hs := Scalar.snd poly Rates.numbers
  have he := inherited.base.grow
  apply Rates.isolated_number
  apply Scalar.implicit (A:=fun _ v => IsLUB s v)
  · exact ((upper h he hs).both (lower (upper h) he hs))
  · exact fun _ => hu
  exact fun _ _ hv => hu.unique hv

theorem algebraic_inf (h : Described s) (hu : IsGLB s u) : IsAlgebraic ℚ u := by
  have hs := Scalar.snd poly Rates.numbers
  have he := inherited.base.grow
  apply Rates.isolated_number
  apply Scalar.implicit (A:=fun _ v => IsGLB s v)
  · exact ((lower h he hs).both (upper (lower h) he hs))
  · exact fun _ => hu
  exact fun _ _ hv => hu.unique hv

/-- A linear objective and a symmetric affine pencil. Equalities, inequalities
    and any finite collection of matrix constraints can use diagonal blocks. -/
structure Program (ι κ : Type) where
  pencil : κ → κ → Affine ι
  goal : Affine ι

namespace Program
variable {κ : Type} [Fintype ι] [Fintype κ]

def values (P : Program ι κ) : Set ℝ :=
  {r | ∃ x : ι → ℝ, (Matrix.of (fun i j => (P.pencil i j).read x)).PosSemidef ∧
    P.goal.read x=r}

lemma definable (P : Program ι κ) : Described P.values := by
  intro α R e f hf
  unfold values
  simp only [mem_ofPred_eq]
  apply project_vector
  intro β S j hj X hX
  have ha := e.more hj
  exact (cone (M:=fun z => Matrix.of fun i k => (P.pencil i k).read (X z))
    (fun i k => (P.pencil i k).definable ha hX)).both
    ((P.goal.definable ha hX).eq (hf.comp hj))

theorem finite_optimum (P : Program ι κ) (h : IsLUB P.values u ∨ IsGLB P.values u) :
    IsAlgebraic ℚ u :=
  h.elim (algebraic_sup P.definable) (algebraic_inf P.definable)

theorem excluded (P : Program ι κ) (h : Transcendental ℚ u) :
    ¬IsLUB P.values u ∧ ¬IsGLB P.values u :=
  ⟨fun ht => h (P.finite_optimum (.inl ht)),fun ht => h (P.finite_optimum (.inr ht))⟩
end Program
end Semidefinite

end PL01.Family.RealSigns
