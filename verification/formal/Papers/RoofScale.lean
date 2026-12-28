import Papers.RoofCell
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Oracle.Ill.Roof
open Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {ε ξ κ α ν M R p a b c h q r s t y z : ℝ} {n k i j d : ℕ}
variable {P Q : Submodule ℝ E} {A B e v w x Y Z : E} {u : E × ℝ} {S : Set (E × ℝ)}

lemma shrink_ball (hr : 0 < R) (hm : 0 ≤ M)
    (hb : z^2+b^2 ≤ R^2) (hd : y^2 ≤ z^2+2*M*a) (hy : y ≤ M) (hy0 : 0 ≤ y)
    (ha : 0 ≤ a) (hac : a ≤ 2*M) (hα : 0 ≤ α) (hαc : α ≤ 1) (hR : 8*M ≤ α*R)
    (hb0 : 0 ≤ b) (hbc : b ≤ R) :
    ∃ γ ∈ Icc (0:ℝ) 1, y^2+(γ*b)^2 ≤ R^2 ∧ (1-γ)*b ≤ α*a := by
  have hm' := hR.trans (mul_le_of_le_one_left hr.le hαc)
  by_cases hl : b ≤ R/2
  · refine ⟨1,⟨zero_le_one,le_rfl⟩,?_,by simpa using mul_nonneg hα ha⟩
    rw [one_mul]
    nlinarith only [pow_le_pow_left₀ hy0 (show y ≤ R/2 by linarith) 2,
      pow_le_pow_left₀ hb0 hl 2,sq_nonneg R]
  let γ := 1-α*a/R
  have h0 : 0 ≤ γ := sub_nonneg.mpr ((div_le_iff₀ hr).mpr
    (by linarith only [hac,hm',hm,mul_le_of_le_one_left ha hαc]))
  have h1 : γ ≤ 1 := sub_le_self _ (by positivity)
  have he : (1-γ)*R=α*a := by unfold γ;field_simp;ring
  refine ⟨γ,⟨h0,h1⟩,?_,(mul_le_mul_of_nonneg_left hbc (sub_nonneg.mpr h1)).trans he.le⟩
  have hd' : 2*M*a ≤ (1-γ)*b^2 := by
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (le_of_not_ge hl) 2) (sub_nonneg.mpr h1)
    linarith only [h2,mul_le_mul_of_nonneg_right hR ha,congrArg (fun t => t*R) he]
  rw [mul_pow]
  linarith only [hd,hb,hd',mul_le_mul_of_nonneg_right
    (pow_le_of_le_one h0 h1 (by decide : (2:ℕ) ≠ 0)) (sq_nonneg b)]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma length_bound (hz : ‖Z‖ ≤ M) (hy : ‖Y‖ ≤ M) :
    ‖Y‖^2 ≤ ‖Z‖^2+2*M*‖Z-Y‖ := by
  have h := norm_le_norm_sub_add Y Z
  rw [norm_sub_rev] at h
  linarith only [mul_le_mul_of_nonneg_right h (add_nonneg (norm_nonneg Y) (norm_nonneg Z)),
    mul_le_mul_of_nonneg_right (add_le_add hz hy) (norm_nonneg (Z-Y))]

end PL01.Family.Oracle.Ill.Roof
