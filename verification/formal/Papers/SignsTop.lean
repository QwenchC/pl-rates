import Papers.SignsOver
/-! Branch on a vanishing leading coefficient before specializing the degree. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}
open scoped Classical
universe u v
variable {α : Type u} {β : Type v} {R : Subring (α → ℝ)} {A B : Polynomial R} {s w : α}

lemma heads (A : R[X]) : ∀ᶠ v in twins R,
    (atVar v.1 A).natDegree=(atVar v.2 A).natDegree ∧
      tint (atVar v.1 A).leadingCoeff=tint (atVar v.2 A).leadingCoeff := by
  induction A using (measure (fun p : R[X] => p.natDegree)).wf.induction with
  | h A ih =>
    by_cases hc : A.natDegree=0
    · have e (s : α) : (atVar s A).natDegree=0 := Nat.eq_zero_of_le_zero (hc ▸ pinpoint A s)
      filter_upwards [test_coeff (A.coeff 0)] with v hv
      rw [leadingCoeff,leadingCoeff,e,e]
      refine ⟨rfl,?_⟩
      change tint ((A.map (atPoint R v.1)).coeff 0)=tint ((A.map (atPoint R v.2)).coeff 0)
      rwa [coeff_map,coeff_map]
    filter_upwards [test_zero A.leadingCoeff,test_coeff A.leadingCoeff,
      ih A.eraseLead (lower (Nat.pos_of_ne_zero hc))] with v hv hw hg
    by_cases hn : atPoint R v.1 A.leadingCoeff=0
    · rwa [strip hn,strip (hv.mp hn)]
    have h1 := front hn;have h2 := front (mt hv.mpr hn)
    rw [h1.1,h2.1,h1.2,h2.2,hw]
    exact ⟨rfl,rfl⟩

lemma vanishing (A : R[X]) :
    ∀ᶠ v in twins R, atVar v.1 A=0 ↔ atVar v.2 A=0 := by
  filter_upwards [heads A] with v hv
  rw [← leadingCoeff_eq_zero,← leadingCoeff_eq_zero,← tint_eq,hv.2,tint_eq]

lemma constant_index (h : p.natDegree=0) (q : ℝ[X]) : index p q=0 := by
  rw [eq_C_of_natDegree_eq_zero h]
  simp [index,rootsOf]

lemma swap_index (A B : R[X]) :
    ∀ᶠ v in twins R, index (atVar v.1 A) (atVar v.1 B)=index (atVar v.2 A) (atVar v.2 B) →
      index (atVar v.1 B) (atVar v.1 A)=index (atVar v.2 B) (atVar v.2 A) := by
  filter_upwards [heads A, heads B,vanishing A,vanishing B] with v a b ha hb he
  by_cases hp : atVar v.1 A=0
  · simp [hp,ha.mp hp,index]
  by_cases hq : atVar v.1 B=0
  · simp [hq,hb.mp hq,index]
  have hw := index_pair hp hq
  rw [a.1,a.2,b.1,b.2,he,← index_pair (mt ha.mpr hp) (mt hb.mpr hq)] at hw
  exact add_left_cancel hw

end PL01.Family.RealSigns
