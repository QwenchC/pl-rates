import Papers.OrderLogic
/-! Boolean combinations and real quantification. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}

namespace Good
lemma iff (p : Good L R P) (e : ∀ z, P z ↔ Q z) : Good L R Q := (funext (fun z => propext (e z))) ▸ p
lemma neg (p : Good L R P) : Good L R (fun z => ¬P z) := L.flip p
lemma both (p : Good L R P) (q : Good L R Q) : Good L R (fun z => P z ∧ Q z) := L.both p q
lemma either (p : Good L R P) (q : Good L R Q) : Good L R (fun z => P z ∨ Q z) :=
  (p.neg.both q.neg).neg.iff fun _ => by tauto
lemma implies (p : Good L R P) (q : Good L R Q) : Good L R (fun z => P z → Q z) :=
  (p.neg.either q).iff fun _ => by tauto
lemma comp (p : Good L R P) (h : Over R S j) : Good L S (fun z => P (j z)) := L.reindex p h
lemma fst (p : Good L R P) : Good L (grow R) (fun z => P z.1) := p.comp (.first R)
lemma ex {D : α → ℝ → Prop} (h : Good L (grow R) (fun z => D z.1 z.2)) :
    Good L R (fun z => ∃ y, D z y) := L.some_real h
lemma all {D : α → ℝ → Prop} (h : Good L (grow R) (fun z => D z.1 z.2)) :
    Good L R (fun z => ∀ y, D z y) :=
  (ex (D:=fun z y => ¬D z y) h.neg).neg.iff fun _ => by simp
lemma pos (h : f∈R) : Good L R (fun z => 0<f z) := L.positive h
lemma lt (h : f∈R) (k : g∈R) : Good L R (fun z => f z<g z) :=
  (pos (L:=L) (R.sub_mem k h)).iff fun _ => sub_pos
lemma le (h : f∈R) (k : g∈R) : Good L R (fun z => f z≤g z) :=
  (lt (L:=L) k h).neg.iff fun _ => not_lt
lemma eq (h : f∈R) (k : g∈R) : Good L R (fun z => f z=g z) :=
  ((le (L:=L) h k).both (le k h)).iff fun _ => le_antisymm_iff.symm
lemma fixed (A : Prop) : Good L R (fun _ => A) := by
  by_cases h : A
  · exact (eq (L:=L) R.zero_mem R.zero_mem).iff fun _ => iff_of_true rfl h
  exact (eq (L:=L) R.zero_mem R.zero_mem).neg.iff fun _ => iff_of_false (fun e => e rfl) h
lemma every {ι : Type*} [Finite ι] {A : α → ι → Prop} (h : ∀ i, Good L R (fun z => A z i)) :
    Good L R (fun z => ∀ i, A z i) := by
  let _ := Fintype.ofFinite ι
  have he (s : Finset ι) : Good L R (fun z => ∀ i∈s, A z i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (fixed (L:=L) (R:=R) True)
    | insert i s _ ih => exact ((h i).both ih).iff fun _ => (Finset.forall_mem_insert _ _ _).symm
  simpa using he Finset.univ
end Good

end PL01.Family.RealSigns
