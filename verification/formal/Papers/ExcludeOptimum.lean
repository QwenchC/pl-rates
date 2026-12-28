import Papers.ExcludeShort
import Papers.OptEliminate
/-! Each optimum coordinate separately forces an algebraic critical root. -/
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns.Rates
variable {κ : Param} {a b c d e t z w x y r p l v K : ℝ}

namespace Deep
variable (H : Deep κ)
include H

lemma star_exclusion : Transcendental ℚ (starZ κ^2) := by
  intro h
  have hz := IsAlgebraic.of_pow (by decide) h
  exact H.exclude (star_spec κ).1.le hz (by
    rw [← star_root,starV];exact (alg_div H.nnum hz).sub (H.m.mul hz))

lemma optimal_value : Transcendental ℚ (rho κ (starZ κ)^2) := by
  intro h
  have he := value_star κ
  unfold denStar at he
  apply H.star_exclusion
  exact quadratic _ _ _ ((h.mul (H.m.pow 2)).sub isAlgebraic_one)
    ((h.mul (H.bnum.sub ((alg_two.mul H.m).mul H.nnum))).sub H.bnum)
    (h.mul (H.nnum.pow 2)) (by linarith) (.inr (.inr
      (mul_ne_zero (sq_pos_of_pos (rho_pos κ _)).ne' (sq_pos_of_pos κ.npos).ne')))

lemma optimal_step : Transcendental ℚ (starStep κ) := by
  intro h
  apply H.star_exclusion
  by_cases hm : κ.m=0
  · have hh := ((h.sub isAlgebraic_one).mul (alg_two.mul H.a))
    have hw : 0<starStep κ-1 := sub_pos.mpr (starStep_mem κ).1
    refine linear _ _ (hh.add isAlgebraic_one) (hh.sub isAlgebraic_one) ?_ (.inl ?_)
    · have hp := κ.ha
      rw [convex_optimal_step hm]
      field_simp;ring
    have hp := κ.ha
    positivity
  have hi : IsAlgebraic ℚ (critK κ (starZ κ)^2) := by
    rw [← critical_eq]
    have he := h.sub isAlgebraic_one
    rw [starStep,add_sub_cancel_left] at he
    exact (isAlgebraic_one.add (H.m.mul he)).pow 2
  have he := step_star κ
  unfold denStar at he
  refine quadratic _ _ _ (hi.mul (H.m.pow 2))
    ((hi.mul (H.bnum.sub ((alg_two.mul H.m).mul H.nnum))).sub (H.nnum.pow 2))
    ((hi.mul (H.nnum.pow 2)).sub ((H.nnum.pow 2).mul H.bnum)) (by linarith) ?_
  exact .inl (mul_ne_zero (sq_pos_of_pos (critK_pos κ _)).ne' (pow_ne_zero _ hm))

end Deep

end PL01.Family.RealSigns.Rates
