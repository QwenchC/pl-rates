import Papers.StepGaps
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

namespace Data
variable (H₀ : Data R P G T Z A τ n) (I : Input R P Z q e) (d : Scale R δ A)
include H₀ I

omit I in
lemma sep (hi : i≤ n) : ‖T i-T n‖ ≤ toll R.L (n+1) := by
  have hb : (i:ℝ) ≤ n := by exact_mod_cast hi
  have h1 := mul_le_mul_of_nonneg_right hb R.Lp.le
  apply (norm_sub_le _ _).trans
  unfold toll
  push_cast
  linarith only [H₀.size _ hi,H₀.size _ le_rfl,h1,R.Lp,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) R.Lp.le]

include d
lemma new_column (hi : i≤ n) :
    A*(off i (n+1):ℝ)-toll R.L (n+1)*raised τ q ≤
    gap A (push n G (answer R A Z q e)) (push n T (nextY R A Z q e (T n))) i (n+1) := by
  have h1 := I.bound_inner (P.sub_mem (H₀.tip _ hi) (H₀.tip _ le_rfl)) A
  have h2 : ‖T i-T n‖*‖q‖ ≤ toll R.L (n+1)*raised τ q :=
    mul_le_mul (H₀.sep hi) (le_max_right _ _) (norm_nonneg _) (R.toll_pos _).le
  have h := (abs_le.mp (h1.trans h2)).1
  rw [inner_sub_right] at h
  rw [gap,new_last I d,push_new,push_old _ _ hi,
    show off i (n+1)=n-i by unfold off;omega,Nat.cast_sub hi]
  unfold bill past
  linarith only [h]

omit H₀ in
lemma adjacent :
    gap A (push n G (answer R A Z q e)) (push n T (nextY R A Z q e (T n))) n (n+1)=0 := by
  rw [gap,new_last I d,push_new,push_old _ _ le_rfl];ring

end Data

end PL01.Family.Coin.Fixed.Core.Steps
