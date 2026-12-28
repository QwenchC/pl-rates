import Papers.SignBoolean
/-! A definable scalar can be named by one real variable and substituted in any formula. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}

namespace Scalar
lemma comp (h : Scalar L R f) (e : Over R S j) : Scalar L S (fun x => f (j x)) :=
  ⟨fun {_ _ _} k => h.app (e.comp k)⟩
lemma fst (h : Scalar L R f) : Scalar L (grow R) (fun z => f z.1) := h.comp (Over.first R)
lemma raw (h : f∈R) : Scalar L R f := ⟨fun {_ _ _} e {_} k => Good.eq (e _ h) k⟩
lemma snd (L : Logic) (R : Subring (α → ℝ)) : Scalar L (grow R) Prod.snd := raw (last R)
lemma graph (h : Scalar L R f) : Good L (grow R) (fun z => f z.1=z.2) :=
  h.app (Over.first R) (last R)
lemma of_graph (h : Good L (grow R) (fun z => f z.1=z.2)) : Scalar L R f :=
  ⟨fun {_ _ _} e {_} hj => h.comp (e.adjoin hj)⟩

lemma bind (h : Scalar L R f) {A : α → ℝ → Prop}
    (k : Good L (grow R) (fun z => A z.1 z.2)) : Good L R (fun x => A x (f x)) :=
  (Good.ex (D:=fun z a => f z=a ∧ A z a) (h.graph.both k)).iff fun _ => by simp

lemma bind₂ (h : Scalar L R f) (k : Scalar L R g) {A : α → ℝ → ℝ → Prop}
    (a : Good L (grow (grow R)) (fun z => A z.1.1 z.1.2 z.2)) : Good L R (fun x => A x (f x) (g x)) :=
  h.bind (A:=fun z t => A z t (g z)) (k.fst.bind (A:=fun z y => A z.1 z.2 y) a)

lemma cmp (h : Scalar L R f) (k : Scalar L R g) {T : ℝ → ℝ → Prop}
    (a : ∀ {β : Type} {S : Subring (β → ℝ)} {p q : β → ℝ}, p∈S → q∈S →
      Good L S (fun z => T (p z) (q z))) : Good L R (fun z => T (f z) (g z)) :=
  h.bind₂ k (A:=fun _ => T) (a (old (last R)) (last _))

lemma lt (h : Scalar L R f) (k : Scalar L R g) : Good L R (fun z => f z<g z) :=
  h.cmp k (T:=(· < ·)) Good.lt
lemma le (h : Scalar L R f) (k : Scalar L R g) : Good L R (fun z => f z≤g z) :=
  h.cmp k (T:=(· ≤ ·)) Good.le
lemma eq (h : Scalar L R f) (k : Scalar L R g) : Good L R (fun z => f z=g z) :=
  h.cmp k (T:=Eq) Good.eq

lemma unary (h : Scalar L R f) {T : ℝ → ℝ}
    (a : ∀ {β : Type} {S : Subring (β → ℝ)} {p : β → ℝ}, p∈S → Scalar L S (fun z => T (p z))) :
    Scalar L R (fun z => T (f z)) := by
  apply of_graph
  exact h.fst.bind (A:=fun z t => T t=z.2) ((a (last (grow R))).app (Over.id _) (old (last R)))

lemma binary (h : Scalar L R f) (k : Scalar L R g) {T : ℝ → ℝ → ℝ}
    (a : ∀ {β : Type} {S : Subring (β → ℝ)} {p q : β → ℝ}, p∈S → q∈S →
      Scalar L S (fun z => T (p z) (q z))) : Scalar L R (fun z => T (f z) (g z)) := by
  apply of_graph
  exact h.fst.bind₂ k.fst (A:=fun z t u => T t u=z.2)
    ((a (old (last (grow R))) (last _)).app (Over.id _) (old (old (last R))))
end Scalar

end PL01.Family.RealSigns
