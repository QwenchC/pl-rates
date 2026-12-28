import Papers.RootProfiles
/-! Transport an arbitrary realizable vector of signs at all polynomial samples and at infinity. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}
open scoped Classical
universe u v
variable {α : Type u} {β : Type v} {R : Subring (α → ℝ)} {A B : Polynomial R} {s w : α}

variable {S : Finset R[X]}

def compatible (S : Finset R[X]) (s w : α) (x y : ℝ) :=
  ∀ D∈S, hue (atVar s D) x=hue (atVar w D) y

lemma count_positive {g : R[X] → ℝ} : 0 < masked s A 1 S g ↔
    ∃ x∈rootsOf (atVar s A), passes s x S g := by
  have he (x : ℝ) : hue (atVar s (1:R[X])) x=1 := by
    simp [hue,tint_pos (show (0:ℝ)<1 by norm_num)]
  rw [masked]
  simp only [he]
  constructor
  · contrapose!
    intro h
    exact le_of_eq (Finset.sum_eq_zero fun _ hx => ite_eq_right (h _ hx))
  rintro ⟨x,hx,h⟩
  exact Finset.sum_pos' (fun _ _ => by split <;> norm_num)
    ⟨x,hx,by rw [ite_eq_left h];norm_num⟩

lemma matched (S : Finset R[X]) (A : R[X]) :
    ∀ᶠ v in twins R, ∀ x∈rootsOf (atVar v.1 A), ∃ y, compatible S v.1 v.2 x y := by
  filter_upwards [mask_test A 1 S] with v hv x hx
  let g (D : R[X]) := hue (atVar v.1 D) x
  have h : 0 < masked v.1 A 1 S g := count_positive.mpr ⟨x,hx,fun _ _ => rfl⟩
  rw [hv g] at h
  obtain ⟨y,_,hy⟩ := count_positive.mp h
  exact ⟨y,fun D hD => (hy D hD).symm⟩

lemma at_ends (S : Finset R[X]) : ∀ᶠ v in twins R,
    (∀ᶠ x in atTop, compatible S v.1 v.2 x x) ∧ (∀ᶠ x in atBot, compatible S v.1 v.2 x x) := by
  have hh : ∀ᶠ v in twins R, ∀ D∈S, (atVar v.1 D).natDegree=(atVar v.2 D).natDegree ∧
      tint (atVar v.1 D).leadingCoeff=tint (atVar v.2 D).leadingCoeff :=
    (eventually_all_finset _).mpr fun D _ => heads D
  filter_upwards [hh] with v hv
  unfold compatible
  constructor
  · apply (eventually_all_finset _).mpr
    intro D hD
    filter_upwards [large (atVar v.1 D),large (atVar v.2 D)] with x h1 h2
    rw [h1,h2,(hv _ hD).2]
  apply (eventually_all_finset _).mpr
  intro D hD
  filter_upwards [small (atVar v.1 D),small (atVar v.2 D)] with x h1 h2
  rw [h1,h2,(hv _ hD).2,(hv _ hD).1]

end PL01.Family.RealSigns
