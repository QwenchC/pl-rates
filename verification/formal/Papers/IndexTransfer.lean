import Papers.SignsTop
import Papers.LowerDegree
/-! Project a Tarski query by induction on the sum of the two formal degrees. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}
open scoped Classical
universe u v
variable {α : Type u} {β : Type v} {R : Subring (α → ℝ)} {A B : Polynomial R} {s w : α}

def Preserved (A B : R[X]) :=
  ∀ᶠ v in twins R, index (atVar v.1 A) (atVar v.1 B)=index (atVar v.2 A) (atVar v.2 B)

lemma ordered (hab : A.natDegree ≤ B.natDegree)
    (ih : ∀ C D : R[X], C.natDegree+D.natDegree<A.natDegree+B.natDegree → Preserved C D) :
    Preserved A B := by
  by_cases h : A.natDegree=0
  · have he (s : α) : (atVar s A).natDegree=0 := Nat.eq_zero_of_le_zero (h ▸ pinpoint A s)
    exact Eventually.of_forall fun _ => (constant_index (he _) _).trans (constant_index (he _) _).symm
  have hp := Nat.pos_of_ne_zero h
  have hr := ih A (reduction A B) (Nat.add_lt_add_left (reduction_lt hp hab) _)
  have ht := ih A.eraseLead B (Nat.add_lt_add_right (lower hp) _)
  unfold Preserved at *
  filter_upwards [hr,ht,test_zero A.leadingCoeff] with v he hf hg
  by_cases hn : atPoint R v.1 A.leadingCoeff=0
  · rwa [strip hn,strip (hg.mp hn)]
  rwa [reduction_index hab hn,reduction_index hab (mt hg.mpr hn)] at he

theorem index_transfer (A B : R[X]) : Preserved A B := by
  induction h : A.natDegree+B.natDegree using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    rcases le_total A.natDegree B.natDegree with e|e
    · exact ordered e fun _ _ h1 => ih _ (h ▸ h1) _ _ rfl
    have he : Preserved B A := ordered e fun _ _ h1 => ih _ (by omega) _ _ rfl
    exact Eventually.mp he (swap_index B A)

lemma votes_test (A B : R[X]) : DiscreteTest R (fun x => votes (atVar x A) (atVar x B)) := by
  have h := index_transfer A (derivative A*B)
  have he (x : α) : atVar x (derivative A*B)=derivative (atVar x A)*atVar x B := by
    rw [map_mul]
    exact congrArg (·*atVar x B) (derivative_map A (atPoint R x)).symm
  unfold Preserved at h
  filter_upwards [h] with v hv
  rw [he,he,index_log,index_log] at hv
  exact mul_left_cancel₀ (by norm_num : (2:ℝ)≠0) hv

end PL01.Family.RealSigns
