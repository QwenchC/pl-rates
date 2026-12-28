import Papers.StepRoot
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

omit [FiniteDimensional ℝ E]
def rise (R : Constants N) (A : ℝ) (Z q : E) :=
  √(liftSq A R.β ⟪Z,q⟫ ‖q‖)

def answer (R : Constants N) (A : ℝ) (Z q e : E) :=
  (-R.β) • q+rise R A Z q • e

def moveZ (R : Constants N) (A : ℝ) (Z q e : E) :=
  Z+((1+R.β*⟪Z,q⟫)/rise R A Z q) • e

structure Input (R : Constants N) (P : Submodule ℝ E) (Z q e : E) : Prop where
  z : Z∈P
  bound : ‖Z‖≤1
  dev : q∈P
  near : ‖q‖≤R.η
  new : e ∈ Pᗮ
  norm : ‖e‖=1

namespace Input
variable (I : Input R P Z q e)
include I

lemma dist : |⟪Z,q⟫|≤‖q‖ :=
  (abs_real_inner_le_norm Z q).trans (mul_le_of_le_one_left (norm_nonneg _) I.bound)

lemma moment (hx : x∈P) (A : ℝ) :
    ⟪answer R A Z q e,x⟫= -R.β*⟪q,x⟫ := by
  rw [answer,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    (P.mem_orthogonal' _).mp I.new _ hx,mul_zero,add_zero]

lemma value (A : ℝ) :
    answer R A Z q e∈extended P e ∧ moveZ R A Z q e∈extended P e := by
  constructor
  · exact (extended P e).add_mem (mem_sup_left (P.smul_mem _ I.dev))
      (mem_sup_right (Submodule.smul_mem _ _ (mem_span_singleton_self _)))
  exact (extended P e).add_mem (mem_sup_left I.z)
      (mem_sup_right (Submodule.smul_mem _ _ (mem_span_singleton_self _)))

lemma same (hx : x∈P) (A : ℝ) : ⟪x,moveZ R A Z q e⟫=⟪x,Z⟫ := by
  rw [moveZ,inner_add_right,real_inner_smul_right,Oracle.Ill.Roof.polar hx I.new,
    mul_zero,add_zero]

lemma bound_inner (hx : x∈P) (A : ℝ) : |⟪answer R A Z q e,x⟫|≤‖x‖*‖q‖ := by
  rw [I.moment hx,abs_mul,abs_neg,abs_of_pos R.rate,mul_comm ‖x‖]
  exact (mul_le_of_le_one_left (abs_nonneg _) (show R.β≤1 by linarith only [R.rate_bound])).trans
    (abs_real_inner_le_norm _ _)
end Input

end PL01.Family.Coin.Fixed.Core.Steps
