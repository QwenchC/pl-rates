import Papers.StepMove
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
omit [InnerProductSpace ℝ E] in
lemma raise_size (h : 0≤τ) (L : ℝ) (hp : 0<L) (q : E) (n : ℕ) :
    toll L n*τ+2*L*‖q‖ ≤ toll L (n+1)*raised τ q := by
  have h1 : toll L n*τ ≤ toll L n*raised τ q :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (by unfold toll;positivity)
  have h2 : 2*L*‖q‖ ≤ 2*L*raised τ q :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  have h3 := mul_nonneg hp.le (show 0≤raised τ q from h.trans (le_max_left _ _))
  unfold toll at *
  push_cast
  linarith only [h1,h2,h3]


namespace Data
variable (H₀ : Data R P G T Z A τ n) (I : Input R P Z q e) (d : Scale R δ A)
include H₀ I

lemma new_row (hj : j≤ n) :
    A*(off (n+1) j:ℝ)-toll R.L (n+1)*raised τ q ≤
    gap A (push n G (answer R A Z q e)) (push n T (nextY R A Z q e (T n))) (n+1) j := by
  have hh := H₀.lower n le_rfl j hj
  have hp : -R.L*‖q‖ ≤ ⟪G j,q⟫ := by
    linarith only [(abs_le.mp ((abs_real_inner_le_norm (G j) q).trans
      (mul_le_mul_of_nonneg_right (H₀.norm _ hj) (norm_nonneg q)))).1]
  have hu := (abs_le.mp ((I.bound_inner (H₀.mem j hj) A).trans
    (mul_le_mul_of_nonneg_right (H₀.norm _ hj) (norm_nonneg q)))).1
  rw [show off (n+1) j=off n j+1 by unfold off;omega,Nat.cast_add,Nat.cast_one]
  unfold gap offset at hh ⊢
  rw [push_new,push_old _ _ hj,push_old _ _ hj,nextY,bill_next,inner_add_right,
    inner_add_right,inner_add_right,real_inner_smul_right,H₀.pair _ hj,
    real_inner_comm (answer R A Z q e) (G j)]
  linarith only [hh,hp,hu,raise_size H₀.nn _ R.Lp q n]

omit H₀ in
include d in
lemma new_last :
    offset A (push n G (answer R A Z q e)) (push n T (nextY R A Z q e (T n))) (n+1) =
      -bill A n+⟪answer R A Z q e,T n⟫ := by
  apply offset_new
  rw [nextY,add_sub_cancel_left]
  exact I.cross d

end Data

end PL01.Family.Coin.Fixed.Core.Steps
