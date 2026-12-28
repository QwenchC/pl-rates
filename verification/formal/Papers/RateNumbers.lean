import Papers.RateDecision
/-! A uniquely specified real over algebraic coefficients is algebraic. Apply to h*, Q and all algebraic steps. -/
open Polynomial Real Set Filter
open scoped Topology Classical
noncomputable section
namespace PL01.Family.RealSigns
variable {α β γ : Type} {R : Subring (α → ℝ)} {S : Subring (β → ℝ)} {T : Subring (γ → ℝ)}
variable {j : β → α} {k : γ → β}
variable {L : Logic} {f g u v : α → ℝ} {P Q : α → Prop} {x y : ℝ}
namespace Rates
variable {κ : Param} {d e c b t w a z r m : ℝ} {n : ℕ}

abbrev numbers := constants (algebraicClosure ℚ ℝ).toSubfield.toSubring Unit

lemma num_mem (f : numbers) (u : Unit) : f.val u ∈ algebraicClosure ℚ ℝ := by
  obtain ⟨a,h,e⟩ := f.property
  rw [← e];exact h

def spec : numbers →+* (algebraicClosure ℚ ℝ) where
  toFun f := ⟨f.val (), num_mem _ _⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma isolated_number (h : Scalar poly numbers (fun _ => x)) : IsAlgebraic ℚ x := by
  obtain ⟨S,H⟩ := isolated (R:=numbers) (P':=fun _ y => x=y) h.graph
  obtain ⟨A,_,hn,he⟩ := H () x rfl (fun _ e => e)
  have hm : (A.map spec).map (algebraMap (algebraicClosure ℚ ℝ) ℝ)=atVar () A := by
    rw [Polynomial.map_map];rfl
  rw [← hm,eval_map_algebraMap] at he
  have hi : IsAlgebraic (algebraicClosure ℚ ℝ) x := by
    refine ⟨A.map spec,?_,he⟩
    intro e
    rw [e,Polynomial.map_zero] at hm
    exact hn hm.symm
  exact Classical.byContradiction fun ht => (show Transcendental ℚ x from ht).algebraicClosure hi

lemma number (h : IsAlgebraic ℚ x) : Scalar poly numbers (fun _ => x) :=
  Scalar.raw ⟨x,mem_algebraicClosure_iff.mpr h,rfl⟩

theorem algebraic_values {p l : ℝ} (H : Interior p l) (hp : IsAlgebraic ℚ p)
    (hl : IsAlgebraic ℚ l) (he : Accept (param H).K) :
    (∀ h : ℝ, IsAlgebraic ℚ h → IsAlgebraic ℚ (rate p l h)) ∧
    IsAlgebraic ℚ (bestStep p l) ∧ IsAlgebraic ℚ (rate p l (bestStep p l)) := by
  have hu := known (number hp) (number hl) H he
  have hb := best_scalar H hu
  exact ⟨fun _ h => isolated_number (algebraic_formula H hu (number h)),isolated_number hb,
    isolated_number (algebraic_formula H hu hb)⟩

end Rates

end PL01.Family.RealSigns
