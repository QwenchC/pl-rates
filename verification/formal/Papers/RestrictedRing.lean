import Papers.ScalarRegion
/-! Ordered-ring formulas augmented by the graph of sine restricted to [-π/2,π/2]. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q H : α → Prop} {x y : ℝ}

def restrictedSine (x y : ℝ) := -(π/2)≤x ∧ x≤π/2 ∧ sin x=y

inductive Formula : {α : Type} → Subring (α → ℝ) → (α → Prop) → Prop
  | pos {α : Type} {R : Subring (α → ℝ)} {f : α → ℝ} (h : f∈(R : Subring _)) : Formula R (fun x => 0 < f x)
  | sine {α : Type} {R : Subring (α → ℝ)} {f g : α → ℝ} (h : f∈(R : Subring _)) (k : g∈R) :
      Formula R (fun x => restrictedSine (f x) (g x))
  | both {α : Type} {R : Subring (α → ℝ)} {P Q : α → Prop} (h : Formula R P) (k : Formula R Q) :
      Formula R (fun x => P x ∧ Q x)
  | flip {α : Type} {R : Subring (α → ℝ)} {P : α → Prop} (h : Formula R P) : Formula R (fun x => ¬P x)
  | reindex {α β : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {j : β → α} {P : α → Prop} (h : Formula R P) (e : Over R S j) :
      Formula S (fun x => P (j x))
  | some_real {α : Type} {R : Subring (α → ℝ)} {P : α → ℝ → Prop} (h : Formula (grow R) (fun z => P z.1 z.2)) :
      Formula R (fun z => ∃ y, P z y)

def trig : Logic where
  holds := Formula
  positive := Formula.pos
  both := Formula.both
  flip := Formula.flip
  reindex := Formula.reindex
  some_real := Formula.some_real

lemma sine_graph (h : Scalar trig R f) (k : Scalar trig R g) :
    Good trig R (fun z => restrictedSine (f z) (g z)) :=
  h.cmp k (T:=restrictedSine) Formula.sine

lemma arcsin_chart [Full R] (h : Scalar trig R f) :
    Scalar trig R (fun z => arcsin (f z)) := by
  let k := (h.min .one).max (Scalar.one.neg)
  apply Scalar.of_graph
  apply (sine_graph (Scalar.snd trig R) k.fst).iff
  intro z
  have he : sin (arcsin (f z.1))=max (min (f z.1) 1) (-1) := by
    rcases le_total (f z.1) 1 with a|a
    · rw [min_eq_left a]
      rcases le_total (-1) (f z.1) with b|b
      · rw [max_eq_left b,sin_arcsin b a]
      rw [max_eq_right b,arcsin_eq_neg_pi_div_two.mpr b,sin_neg,sin_pi_div_two]
    rw [min_eq_right a,max_eq_left (by norm_num),arcsin_eq_pi_div_two.mpr a,sin_pi_div_two]
  rw [← he]
  exact ⟨fun e => strictMonoOn_sin.injOn ⟨neg_pi_div_two_le_arcsin _,arcsin_le_pi_div_two _⟩
    ⟨e.1,e.2.1⟩ e.2.2.symm,fun h => by rw [← h];exact ⟨neg_pi_div_two_le_arcsin _,
      arcsin_le_pi_div_two _,rfl⟩⟩

lemma sine_chart (h : Scalar trig R f) (e : ∀ z, f z∈Icc (-(π/2)) (π/2)) :
    Scalar trig R (fun z => sin (f z)) := by
  apply Scalar.of_graph
  exact (sine_graph h.fst (Scalar.snd trig R)).iff fun z =>
    ⟨fun h => h.2.2,fun h => ⟨(e _).1,(e _).2,h⟩⟩

end PL01.Family.RealSigns
