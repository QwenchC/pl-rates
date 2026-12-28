import Papers.StepBlend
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
namespace Approx
variable (H₀ : Approx R P G v A τ N)
include H₀

lemma useful (hi : i<N) (ht : 0≤τ) (h : ‖v‖^2≤1) :
    R.B^2/2-R.J*τ ≤ ⟪v,adjust R G v τ i⟫ := by
  rw [adjust,inner_sub_right,H₀.worth,real_inner_smul_right,real_inner_self_eq_norm_sq,
    R.central,bsq R.enough]
  have hh := mul_le_of_le_one_right (mul_nonneg R.Jp.le ht) h
  linarith only [hh,least R.enough hi]

lemma capped (hi : i<N) (ht : 0≤τ) (he : τ≤R.η) (h : ‖v‖^2≤1) :
    ‖adjust R G v τ i‖ ≤ R.Q := by
  have hv : ‖v‖ ≤1 := by nlinarith only [h]
  apply (norm_sub_le _ _).trans
  rw [R.lengths,norm_smul,Real.norm_of_nonneg (mul_nonneg R.Jp.le ht)]
  exact add_le_add (H₀.size hi) ((mul_le_of_le_one_right (mul_nonneg R.Jp.le ht) hv).trans
    (mul_le_of_le_one_right R.Jp.le (he.trans R.small)))

end Approx

end PL01.Family.Coin.Fixed.Core.Steps
