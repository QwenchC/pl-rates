import Papers.Projection
/-! The closure operations of a first-order ordered-ring description with a specified coefficient ring. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}

lemma Over.id (R : Subring (α → ℝ)) : Over R R (fun x => x) := fun _ h => h
lemma Over.first (R : Subring (α → ℝ)) : Over R (grow R) Prod.fst := fun _ h => old h
lemma Over.comp (h : Over R S j) (e : Over S T k) : Over R T (fun x => j (k x)) :=
  fun _ u => e _ (h _ u)

structure Logic where
  holds : {α : Type} → Subring (α → ℝ) → (α → Prop) → Prop
  positive : ∀ {α R} {f : α → ℝ}, f∈(R : Subring _) → holds R (fun x => 0 < f x)
  both : ∀ {α R} {P Q : α → Prop}, holds R P → holds R Q → holds R (fun x => P x ∧ Q x)
  flip : ∀ {α R} {P : α → Prop}, holds R P → holds R (fun x => ¬P x)
  reindex : ∀ {α β R S} {j : β → α} {P : α → Prop}, holds R P → Over R S j →
    holds S (fun x => P (j x))
  some_real : ∀ {α R} {P : α → ℝ → Prop},
    holds (grow R) (fun z => P z.1 z.2) → holds R (fun z => ∃ y, P z y)

def poly : Logic where
  holds := DiscreteTest
  positive := by
    intro α R f hf
    have h : ∀ᶠ v in twins R, tint (f v.1)=tint (f v.2) := on_ring hf
    filter_upwards [h] with v hv
    have he (x : ℝ) : 0<x ↔ tint x=1 := by
      rcases lt_trichotomy x 0 with e|e|e
      · norm_num [tint_neg e,e.not_gt]
      · simp [e]
      simp [tint_pos e,e]
    exact propext (by rw [he,hv,he])
  both := fun p q => Eventually.mono (Eventually.and p q) fun _ e => congrArg₂ And e.1 e.2
  flip := fun p => Eventually.mono p fun _ e => congrArg Not e
  reindex := pull
  some_real := project

def Good (L : Logic) (R : Subring (α → ℝ)) (P : α → Prop) := L.holds R P

structure Scalar (L : Logic) (R : Subring (α → ℝ)) (f : α → ℝ) : Prop where
  app : ∀ {β : Type} {S : Subring (β → ℝ)} {j : β → α}, Over R S j →
    ∀ {v : β → ℝ}, v∈S → Good L S (fun x => f (j x)=v x)

end PL01.Family.RealSigns
