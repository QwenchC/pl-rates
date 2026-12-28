import Papers.StepReply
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
namespace Input
variable (I : Input R P Z q e) (d : Scale R δ A)
include I d

lemma root_pos : 0<rise R A Z q := sqrt_pos.mpr (d.root_bounds (I.near.trans R.small) I.dist).1

lemma tight : ⟪answer R A Z q e,moveZ R A Z q e⟫=1 := by
  have hp := I.root_pos d
  rw [moveZ,inner_add_right,I.moment I.z,real_inner_comm Z q,real_inner_smul_right,
    answer,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    Oracle.Ill.Roof.polar I.dev I.new,real_inner_self_eq_norm_sq,I.norm]
  field_simp
  ring

lemma drop : ‖moveZ R A Z q e‖^2≤‖Z‖^2+1/A-R.κ*‖q‖^2 := by
  rw [moveZ,Oracle.Ill.Roof.pyth I.z (Pᗮ.smul_mem _ I.new),norm_smul,
    Real.norm_eq_abs,I.norm,mul_one,sq_abs,rise]
  linarith only [d.reduction (I.near.trans R.small) I.dist]

lemma length : ‖answer R A Z q e‖^2=A+2*A*R.β*⟪Z,q⟫+R.β*‖q‖^2 := by
  rw [answer,Oracle.Ill.Roof.pyth (P.smul_mem _ I.dev) (Pᗮ.smul_mem _ I.new),
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,I.norm,mul_one,mul_pow,
    sq_abs,sq_abs,rise,sq_sqrt (d.root_bounds (I.near.trans R.small) I.dist).1.le,liftSq]
  ring

lemma cross :
    ⟪answer R A Z q e,(2*A) • Z+q+answer R A Z q e⟫=A := by
  rw [inner_add_right,inner_add_right,real_inner_smul_right,I.moment I.z,I.moment I.dev,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,I.length d,real_inner_comm Z q]
  ring

lemma almost : |‖answer R A Z q e‖^2-A|≤‖q‖ := by
  rw [I.length d,add_assoc,add_sub_cancel_left]
  exact d.dot_cost (I.near.trans R.small) I.dist

lemma short : ‖answer R A Z q e‖ ≤ R.L := by
  apply d.size_norm (norm_nonneg _)
  linarith only [(abs_le.mp (I.almost d)).2,I.near,R.small,d.unit]

lemma step : ‖(2*A) • Z+q+answer R A Z q e‖ ≤ 5*R.L := by
  apply (norm_add_le _ _).trans
  have h := norm_add_le ((2*A) • Z) q
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by have := d.Ap;positivity)] at h
  linarith only [h,mul_le_of_le_one_right (show 0≤2*A by have := d.Ap;positivity)
    I.bound,I.near,R.small,d.top,I.short d,R.positive]
end Input

end PL01.Family.Coin.Fixed.Core.Steps
