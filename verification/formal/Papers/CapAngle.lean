import Papers.SmallSigns
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold

variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

def C (θ : ℝ) := (θ-cos θ*sin θ)/sin θ^2
def Region (θ : ℝ) := θ∈Ioc 0 (π/2)

namespace Region
variable (H : Region θ)
include H
lemma lt : θ<π := H.2.trans_lt (by linarith [pi_pos])
lemma pos : 0<θ := H.1
lemma s : 0 < sin θ := sin_pos_of_pos_of_lt_pi H.1 H.lt
lemma c : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [H.1,pi_pos],H.2⟩
lemma small : θ^2<5/2 := by nlinarith only [H.1,H.2,pi_lt_d2]
lemma corner : (1-cos θ)/sin θ < C θ := by
  rw [C,div_lt_div_iff₀ H.s (sq_pos_of_pos H.s)]
  linarith only [mul_lt_mul_of_pos_left (sin_lt H.pos) H.s]
lemma cpos : 0<C θ := (div_nonneg (sub_nonneg.mpr (cos_le_one θ)) H.s.le).trans_lt H.corner
lemma half_angle : 0<C θ*cos (θ/2)-sin (θ/2) := by
  have hp : 0<θ/2 := half_pos H.pos
  have ht : θ/2<π/2 := half_lt_self H.pos |>.trans_le H.2
  have h := H.corner
  rw [div_lt_iff₀ H.s] at h
  have hs := sin_two_mul (θ/2)
  have he := cos_two_mul' (θ/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at hs he
  apply pos_of_mul_pos_left _ (sin_pos_of_pos_of_lt_pi hp (ht.trans (by linarith [pi_pos]))).le
  linarith only [h,he,sin_sq_add_cos_sq (θ/2),congrArg (C θ*·) hs]
lemma der : HasDerivAt C (2*delta θ/sin θ^3) θ := by
  have hs := H.s
  convert ((hasDerivAt_id' θ).sub ((hasDerivAt_cos θ).mul (hasDerivAt_sin θ))).div
    ((hasDerivAt_sin θ).pow 2) (by exact (sq_pos_of_pos hs).ne') using 1 <;> try rfl
  norm_num [delta]
  field_simp
  linear_combination -sin θ * sin_sq_add_cos_sq θ
lemma cW : W θ=C θ*S θ^2/θ := by
  have he := H.pos
  have hs := H.s
  rw [W,C,S,S,sin_two_mul]
  field_simp
end Region
lemma C_strict : StrictMonoOn C (Ioc 0 (π/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun t ht => (Region.der ht).continuousAt.continuousWithinAt)
  intro t ht
  have H : Region t := interior_subset ht
  rw [H.der.deriv]
  exact div_pos (mul_pos two_pos (delta_mono H.1 H.lt)) (pow_pos H.s _)
lemma C_right : C (π/2)=π/2 := by simp [C]
lemma Region.norm (H : Region θ) : 1+C θ^2<4 := by
  have hu := (C_strict.monotoneOn H (right_mem_Ioc.mpr (half_pos pi_pos)) H.2).trans_eq C_right
  nlinarith only [hu,H.cpos,pi_lt_d2]

end PL01.Family.Relative.Threshold
