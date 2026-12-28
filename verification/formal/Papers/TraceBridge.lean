import Papers.Arena
/-! Complete an ordered graph by filling its jumps. No countability of the
jump times is needed. The order is imposed by a strictly increasing clock. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
namespace Fill
variable {D : Type*} [MetricSpace D] {R : D → D → Prop} {c : D → ℝ}
  {A W : Set D} {x y : D} {a b t : ℝ}


def Coherent (R : D → D → Prop) (c : D → ℝ) (a b : ℝ) (W : Set D) :=
  (∀ x ∈ W, c x ∈ Icc a b) ∧ ∀ x ∈ W, ∀ y ∈ W, R x y ∨ R y x

structure Bridge (R : D → D → Prop) (c : D → ℝ) (A : Set D) (a b : ℝ) : Prop where
  cc : Continuous c
  closed : IsClosed {p : D × D | R p.1 p.2}
  raw : Coherent R c a b A
  lo : ∃ x ∈ A, c x=a
  hi : ∃ x ∈ A, c x=b
  up : ∀ {x y}, R x y → c x ≤ c y
  strict : ∀ {x y}, R x y → c x=c y → x=y
  bounded : ∀ W, A ⊆ W → Coherent R c a b W → Bornology.IsBounded W
  divide : ∀ {x y}, R x y → c x < c y →
    (∀ w ∈ A, (R x w ∨ R w x) ∧ (R y w ∨ R w y)) →
    (∃ w ∈ A, c x<c w ∧ c w<c y) ∨
    ∃ z, R z z ∧ c x < c z ∧ c z < c y ∧
      (∀ w, R w x → R w y → R w z) ∧ (∀ w, R x w → R y w → R z w)

omit [MetricSpace D] in
lemma maximal_graph (h : Coherent R c a b A) :
    ∃ W, A ⊆ W ∧ Maximal (Coherent R c a b) W := by
  refine zorn_subset_nonempty {W | Coherent R c a b W} ?_ A h
  intro S hs hc _
  refine ⟨⋃₀ S,⟨?_,?_⟩,fun w hw => subset_sUnion_of_mem hw⟩
  · rintro x ⟨W,hW,hx⟩;exact (hs hW).1 _ hx
  rintro x ⟨P,hP,hx⟩ y ⟨Q,hQ,hy⟩
  rcases hc.total hP hQ with h|h
  · exact (hs hQ).2 _ (h hx) _ hy
  exact (hs hP).2 _ hx _ (h hy)

namespace Bridge
variable (H : Bridge R c A a b)
include H

lemma direct (h : Coherent R c a b W) (hx : x ∈ W) (hy : y ∈ W) (hlt : c x ≤ c y) :
    R x y := by
  rcases h.2 x hx y hy with h|h
  · exact h
  have he := H.strict h (le_antisymm (H.up h) hlt)
  exact he ▸ h

lemma completion (h : Coherent R c a b W) : Coherent R c a b (closure W) := by
  refine ⟨fun _ hx => closure_minimal (show W ⊆ c ⁻¹' Icc a b from fun x => h.1 x)
    (isClosed_Icc.preimage H.cc) hx,?_⟩
  let S := {p : D × D | R p.1 p.2}
  have hs : W ×ˢ W ⊆ S ∪ Prod.swap ⁻¹' S :=
    fun _ hp => h.2 _ hp.1 _ hp.2
  have hh := closure_minimal hs (H.closed.union (H.closed.preimage continuous_swap))
  rw [closure_prod_eq] at hh
  exact fun x hx y hy => hh (show (x,y) ∈ closure W ×ˢ closure W from ⟨hx,hy⟩)

lemma compact [ProperSpace D] (hw : A ⊆ W) (hm : Maximal (Coherent R c a b) W) :
    IsCompact W := by
  exact isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_of_closure_subset (hm.2 (H.completion hm.1) subset_closure),H.bounded W hw hm.1⟩
end Bridge

end Fill

end PL01.Family.Interp.Billiard
