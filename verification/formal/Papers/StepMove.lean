import Papers.StepGain
import Papers.StepGram
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {R : Constants N}

def nextY (R : Constants N) (A : ℝ) (Z q e y : E) :=
  y+((2*A) • Z+q+answer R A Z q e)
def raised (τ : ℝ) (q : E) := max τ ‖q‖

omit [FiniteDimensional ℝ E]

namespace Data
variable (H₀ : Data R P G T Z A τ n) (I : Input R P Z q e) (d : Scale R δ A)
include H₀ I

include d
lemma gram_push (h : n+1<N) :
    Approx R (extended P e) (push n G (answer R A Z q e)) (moveZ R A Z q e)
      A (raised τ q) (n+1) := by
  have hu := I.value A
  have ht : ‖q‖ ≤ raised τ q := le_max_right _ _
  have hr := (norm_nonneg q).trans ht
  apply H₀.toApprox.extend le_sup_left hu.1 (I.short d) hu.2 (I.tight d)
    (fun i hi => (I.same (H₀.mem i hi) A).trans (H₀.pair i hi)) (le_max_left _ _)
  · rw [Core.inside h,div_one]
    exact (I.almost d).trans (ht.trans (le_mul_of_one_le_left hr (by linarith only [R.positive])))
  intro i hi
  apply (I.bound_inner (H₀.mem i hi) A).trans
  exact mul_le_mul (by linarith only [H₀.norm i hi,R.positive]) ht (norm_nonneg _)
    (by have := R.Lp;positivity)

lemma mass_push :
    ‖moveZ R A Z q e‖^2≤past (n+1)/A-R.κ*raised τ q^2 := by
  rw [past_next,add_div,raised]
  rcases le_total τ ‖q‖ with h|h
  · rw [max_eq_right h]
    linarith only [H₀.mass,I.drop d,mul_nonneg R.spent.le (sq_nonneg τ)]
  rw [max_eq_left h]
  linarith only [H₀.mass,I.drop d,mul_nonneg R.spent.le (sq_nonneg ‖q‖)]

lemma place :
    nextY R A Z q e (T n) ∈ extended P e ∧
    ‖nextY R A Z q e (T n)‖ ≤ ((n+1:ℕ)+1:ℝ)*(5*R.L) := by
  refine ⟨(extended P e).add_mem (mem_sup_left (H₀.tip _ le_rfl))
    ((extended P e).add_mem (mem_sup_left (P.add_mem (P.smul_mem _ I.z) I.dev)) (I.value A).1),?_⟩
  apply (norm_add_le _ _).trans
  push_cast
  linarith only [H₀.size _ le_rfl,I.step d]

end Data

end PL01.Family.Coin.Fixed.Core.Steps
