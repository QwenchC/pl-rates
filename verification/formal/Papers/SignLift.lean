import Papers.SignsMatch
import Papers.SignCells
/-! Finite sign lifting for one existential real variable. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}
open scoped Classical
universe u v
variable {α : Type u} {β : Type v} {R : Subring (α → ℝ)} {A B : Polynomial R} {s w : α}

def pool (S : Finset R[X]) := S ∪ S.biUnion (fun A => S.image (fun B => derivative (A*B)))

theorem lifting (S : Finset R[X]) :
    ∀ᶠ v in twins R, ∀ x : ℝ, ∃ y, compatible S v.1 v.2 x y := by
  have h0 : ∀ᶠ v in twins R, ∀ A∈pool S,
      ∀ x∈rootsOf (atVar v.1 A), ∃ y, compatible S v.1 v.2 x y :=
    (eventually_all_finset _).mpr fun _ _ => matched S _
  filter_upwards [at_ends S,h0] with v e H x
  let D := cuts v.1 S
  by_cases hx : x∈D
  · obtain ⟨A,hA,he⟩ := Finset.mem_biUnion.mp hx
    exact H A (Finset.mem_union_left _ hA) _ he
  by_cases hr : (D.filter (x < ·)).Nonempty
  · by_cases hl : (D.filter (· < x)).Nonempty
    · obtain ⟨a,ha,hm⟩ := Finset.exists_max_image _ id hl
      obtain ⟨b,hb,hn⟩ := Finset.exists_min_image _ id hr
      obtain ⟨ha,hax⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb,hxb⟩ := Finset.mem_filter.mp hb
      have ht : ∀ t∈Ioo a b, t∉cuts v.1 S := by
        intro t h ht
        rcases lt_trichotomy t x with k|k|k
        · exact h.1.not_ge (hm _ (Finset.mem_filter.mpr ⟨ht,k⟩))
        · exact hx (k ▸ ht)
        exact h.2.not_ge (hn _ (Finset.mem_filter.mpr ⟨ht,k⟩))
      obtain ⟨A,hA,B,hB,u,hu,hv⟩ := midpoint ha hb (hax.trans hxb)
      have hd : derivative (A*B)∈pool S :=
        Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨A,hA,Finset.mem_image.mpr ⟨B,hB,rfl⟩⟩)
      obtain ⟨y,hy⟩ := H _ hd u hv
      exact ⟨y,fun _ h => (color isPreconnected_Ioo ⟨hax,hxb⟩ hu ht h).trans (hy _ h)⟩
    obtain ⟨y,hy,h⟩ := (e.2.and (eventually_lt_atBot x)).exists
    have ht : ∀ t∈Iic x, t∉cuts v.1 S := by
      intro t ht hg
      exact hl ⟨t,Finset.mem_filter.mpr ⟨hg,lt_of_le_of_ne ht (fun eq => hx (eq ▸ hg))⟩⟩
    exact ⟨y,fun _ hD => (color isPreconnected_Iic (show x∈Iic x from le_refl x) (show y∈Iic x from h.le) ht hD).trans (hy _ hD)⟩
  obtain ⟨y,hy,h⟩ := (e.1.and (eventually_gt_atTop x)).exists
  have ht : ∀ t∈Ici x, t∉cuts v.1 S := by
    intro t ht hg
    exact hr ⟨t,Finset.mem_filter.mpr ⟨hg,lt_of_le_of_ne ht (fun eq => hx (eq.symm ▸ hg))⟩⟩
  exact ⟨y,fun _ hD => (color isPreconnected_Ici (show x∈Ici x from le_refl x) (show y∈Ici x from h.le) ht hD).trans (hy _ hD)⟩

end PL01.Family.RealSigns
