import Papers.SignLift
import Papers.FiberRing
/-! Real projection over an arbitrary coefficient subring of real-valued functions. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}
open scoped Classical
universe u v
variable {α : Type u} {β : Type v} {R : Subring (α → ℝ)} {A B : Polynomial R} {s w : α}

lemma swap {P : α × α → Prop} (h : ∀ᶠ v in twins R, P v) :
    ∀ᶠ v in twins R, P (v.2,v.1) := by
  obtain ⟨S,H⟩ := h
  exact ⟨S,fun x y e => H y x (fun _ f => (e _ f).symm)⟩

lemma pull {Y : α → β} {Z : Type*} {W : Subring (Z → ℝ)} {j : Z → α}
    (h : DiscreteTest R Y) (e : Over R W j) : DiscreteTest W (fun z => Y (j z)) := by
  obtain ⟨S,H⟩ := tests.mp h
  have he : ∀ᶠ v in twins W, ∀ f ∈ S, tint (f.val (j v.1))=tint (f.val (j v.2)) :=
    (eventually_all_finset _).mpr fun f _ => on_ring (e _ f.property)
  exact he.mono fun _ i => H _ _ i

lemma up (S : Finset (grow R)) : ∀ᶠ v in twins R, ∀ x : ℝ, ∃ y, sees S (v.1,x) (v.2,y) := by
  have he (f : grow R) : ∃ P : R[X], ∀ z : α × ℝ, eval z.2 (atVar z.1 P)=f.val z := by
    obtain ⟨P,hP⟩ := grow_def.mp f.property
    exact ⟨P,congrFun hP⟩
  choose P hP using he
  filter_upwards [lifting (S.image P)] with v hv x
  obtain ⟨y,hy⟩ := hv x
  refine ⟨y,fun D h => ?_⟩
  rw [← hP,← hP]
  exact hy (P D) (Finset.mem_image.mpr ⟨D,h,rfl⟩)

theorem project {P : α → ℝ → Prop} (h : DiscreteTest (grow R) (fun z => P z.1 z.2)) :
    DiscreteTest R (fun x => ∃ y, P x y) := by
  obtain ⟨S,H⟩ := tests.mp h
  have e : ∀ᶠ v in twins R, (∃ x, P v.1 x) → ∃ y, P v.2 y := by
    filter_upwards [up S] with v hv
    rintro ⟨x,hx⟩
    obtain ⟨y,hy⟩ := hv x
    exact ⟨y,(H _ _ hy).mp hx⟩
  exact (e.and (swap e)).mono fun _ f => propext ⟨f.1,f.2⟩

end PL01.Family.RealSigns
