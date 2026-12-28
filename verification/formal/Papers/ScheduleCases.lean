import Family.Classify
/-! The three alternatives after deleting zero steps, stated for the entire schedule. -/
open Real Set Filter
noncomputable section
namespace PL01.Family.Schedule
variable {κ : Param} {l : List ℝ}

def Alternatives (κ : Param) (l : List ℝ) : Prop :=
  (∀ h ∈ l, h ≠ 0 → Small κ h) ∨
  (∀ h ∈ l, h ≠ 0 → Large κ h) ∨
  ∃ h, ∀ t ∈ l, t ≠ 0 → h=t

theorem cases_iff (κ : Param) (l : List ℝ) :
    worst κ l=product κ l ↔ Alternatives κ l := by
  rw [product_iff]
  constructor
  · intro h
    by_cases ha : ∀ t ∈ l, t ≠ 0 → Small κ t
    · exact Or.inl ha
    by_cases hb : ∀ t ∈ l, t ≠ 0 → Large κ t
    · exact Or.inr (Or.inl hb)
    push Not at ha hb
    obtain ⟨t,ht,hn,hnt⟩ := ha
    obtain ⟨s,hs,hm,hms⟩ := hb
    have he := ((h t ht hn s hs hm).resolve_left (fun g => hnt g.1)).resolve_left (fun g => hms g.2)
    subst s
    refine Or.inr (Or.inr ⟨t,fun u hu hn' => ?_⟩)
    exact ((h t ht hn u hu hn').resolve_left (fun g => hnt g.1)).resolve_left (fun g => hms g.1)
  rintro (h|h|⟨v,h⟩) t ht hn s hs hm
  · exact Or.inl ⟨h t ht hn,h s hs hm⟩
  · exact Or.inr (Or.inl ⟨h t ht hn,h s hs hm⟩)
  exact Or.inr (Or.inr ((h t ht hn).symm.trans (h s hs hm)))

theorem schedule_result (κ : Param) (l : List ℝ) :
    IsGreatest (scores.{0} κ l) (worst κ l) ∧
    (worst κ l=product κ l ↔ Alternatives κ l) ∧
    (¬Alternatives κ l → worst κ l < product κ l) :=
  ⟨greatest κ l,cases_iff κ l,fun h => lt_of_le_of_ne (worst_le κ l)
    (fun e => h ((cases_iff κ l).mp e))⟩

end PL01.Family.Schedule
