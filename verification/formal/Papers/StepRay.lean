import Papers.StepLift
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
lemma clip_ray (h : R.η < ‖q‖) (hq : q∈P) :
    ∃ u∈P, ‖u‖=R.η ∧ ∃ a : ℝ, 1≤a ∧ q=a • u := by
  have hq0 := R.radius.trans h
  refine ⟨(R.η/‖q‖) • q,P.smul_mem _ hq,?_,‖q‖/R.η,
    (one_le_div R.radius).mpr h.le,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (div_pos R.radius hq0).le,div_mul_cancel₀ _ hq0.ne']
  rw [smul_smul,div_mul_div_cancel₀ R.radius.ne',div_self hq0.ne',one_smul]

namespace Input
variable (I : Input R P Z q e) (d : Scale R δ A)
include I

lemma ray (ha : 1≤a) (A : ℝ) :
    ⟪answer R A Z q e,a • q⟫ ≤ ⟪answer R A Z q e,q⟫ := by
  rw [real_inner_smul_right,I.moment I.dev,real_inner_self_eq_norm_sq]
  have hh := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr R.rate.le) (sq_nonneg ‖q‖)
  simpa only [one_mul] using mul_le_mul_of_nonpos_right ha hh

include d in
lemma dominates (hx : x∈P) (hs : ‖x‖≤R.L) :
    ⟪x,answer R A Z q e⟫ ≤ ‖answer R A Z q e‖^2 := by
  rw [real_inner_comm]
  have hx₁ := (le_abs_self _).trans (I.bound_inner hx A)
  have hx₂ := mul_le_mul_of_nonneg_right hs (norm_nonneg q)
  have h₁ := R.short (norm_nonneg q) I.near
  have h₂ := (abs_le.mp (I.almost d)).1
  linarith only [hx₁,hx₂,h₁,h₂,d.unit,
    mul_le_mul_of_nonneg_right R.positive (norm_nonneg q),norm_nonneg q]

end Input

end PL01.Family.Coin.Fixed.Core.Steps
