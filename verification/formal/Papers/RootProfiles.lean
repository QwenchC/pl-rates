import Papers.IndexTransfer
/-! Recover the number of roots with any prescribed sign vector from signed queries. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}
open scoped Classical
universe u v
variable {α : Type u} {β : Type v} {R : Subring (α → ℝ)} {A B : Polynomial R} {s w : α}

variable {S : Finset R[X]} {g : R[X] → ℝ}

def passes (s : α) (x : ℝ) (S : Finset R[X]) (g : R[X] → ℝ) : Prop :=
  ∀ D ∈ S, hue (atVar s D) x=g D

def masked (s : α) (A B : R[X]) (S : Finset R[X]) (g : R[X] → ℝ) :=
  ∑ x∈rootsOf (atVar s A), if passes s x S g then hue (atVar s B) x else 0

lemma split_vote (s : α) (A B D : R[X]) (S : Finset R[X]) (g : R[X] → ℝ) :
    2*masked s A B (insert D S) g =
    if g D=0 then 2*(masked s A B S g-masked s A (B*D*D) S g)
    else if g D=1 then masked s A (B*D) S g+masked s A (B*D*D) S g
    else if g D= -1 then masked s A (B*D*D) S g-masked s A (B*D) S g
    else 0 := by
  have he (x : ℝ) : passes s x (insert D S) g ↔ hue (atVar s D) x=g D ∧ passes s x S g :=
    Finset.forall_mem_insert _ _ _
  have hm (x : ℝ) (B E : R[X]) :
      hue (atVar s (B*E)) x=hue (atVar s B) x*hue (atVar s E) x := by
    rw [map_mul,hue,eval_mul,tint_mul];rfl
  unfold masked
  rw [Finset.mul_sum]
  split_ifs with h k j
  all_goals try rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  all_goals try rw [← Finset.sum_add_distrib]
  all_goals try rw [← Finset.sum_sub_distrib]
  all_goals first | apply Finset.sum_congr rfl | apply Finset.sum_eq_zero
  all_goals
    intro x _
    by_cases e : passes s x S g
    · rcases tint_cases (eval x (atVar s D)) with t|t|t <;>
        change hue (atVar s D) x=_ at t <;>
        simp only [he,hm,e,t,and_true] <;>
        split_ifs <;> first | ring1 | exfalso;grind
    simp [he,e]

theorem mask_test (A B : R[X]) (S : Finset R[X]) :
    ∀ᶠ v in twins R, ∀ g, masked v.1 A B S g=masked v.2 A B S g := by
  induction S using Finset.induction_on generalizing B with
  | empty =>
    have he := votes_test A B
    unfold DiscreteTest at he
    filter_upwards [he] with v hv g
    simpa [masked,passes,votes] using hv
  | @insert D S _ ih =>
    filter_upwards [ih B,ih (B*D),ih (B*D*D)] with v e f h g
    apply mul_left_cancel₀ (by norm_num : (2:ℝ)≠0)
    rw [split_vote,split_vote,e g,f g,h g]

end PL01.Family.RealSigns
