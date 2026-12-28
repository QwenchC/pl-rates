import Papers.OrbitEnds
/-! Direct estimates from the two endpoint inequalities, without parameter differentiation. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
variable {S F : ℝ → ℝ}
namespace Orbit
variable (U : Orbit p ℓ z S F)
include U

lemma lower (h0 : 0≤P ℓ S F (-z)) :
    2*z*P ℓ S F (-z) ≤ n ℓ z*(S z-S (-z)) := by
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope (fun u => R ℓ u*S u)
    (fun u => gamma ℓ u*P ℓ S F u) (neg_lt_self U.hz)
    (fun _ e => (U.rsd (U.inside_arc e)).continuousAt.continuousWithinAt)
    (fun _ e => U.rsd (U.inside_arc (Ioo_subset_Icc_self e)))
  have hi := Ioo_subset_Icc_self hs
  have hb := mul_le_mul (gamma_min U.lt U.ht hi) (U.end_P hi) h0 (gp U.lt (U.inside_arc hi)).le
  have he := (eq_div_iff (sub_ne_zero.mpr (neg_lt_self U.hz).ne')).mp h
  rw [R_even] at he
  have h1 : R ℓ z=gamma ℓ z*n ℓ z := by
    have hv := vp U.lt U.right
    rw [R,gamma,show n ℓ z=V ℓ z^2 from (vs U.lt U.right).symm]
    field_simp
  rw [h1] at he
  apply le_of_mul_le_mul_left _ (gp U.lt U.right)
  linarith only [he,mul_le_mul_of_nonneg_left hb U.hz.le]

lemma upper (h0 : 0≤Q S F (-z)) :
    w z*(F z-F (-z)) ≤ 2*z*Q S F z := by
  obtain ⟨s,hs,h⟩ := exists_hasDerivAt_eq_slope (fun u => R ℓ u*F u)
    (fun u => (p*S u-u*F u)/gamma ℓ u) (neg_lt_self U.hz)
    (fun _ e => (U.rfd (U.inside_arc e)).continuousAt.continuousWithinAt)
    (fun _ e => U.rfd (U.inside_arc (Ioo_subset_Icc_self e)))
  have hi := Ioo_subset_Icc_self hs
  have h1 : p*S s-s*F s≤Q S F z := le_trans
    (show p*S s-s*F s≤Q S F s by unfold Q;linarith [mul_le_of_le_one_left (U.nn _ hi).1 U.hu.le])
    (U.maxQ hi)
  have hb := (div_le_div_of_nonneg_right h1 (gp U.lt (U.inside_arc hi)).le).trans
    (div_le_div_of_nonneg_left (h0.trans U.end_Q) (gp U.lt U.right) (gamma_min U.lt U.ht hi))
  have he := (eq_div_iff (sub_ne_zero.mpr (neg_lt_self U.hz).ne')).mp h
  rw [R_even] at he
  have h2 : R ℓ z=w z/gamma ℓ z := by
    have hw := wp U.right
    have hv := vp U.lt U.right
    rw [R,gamma,show w z=W z^2 from (ws U.right).symm]
    field_simp
  rw [h2] at he
  have h3 := mul_le_mul_of_nonneg_left hb U.hz.le
  have h4 : w z/gamma ℓ z*(F z-F (-z))≤2*z*(Q S F z/gamma ℓ z) := by linarith only [he,h3]
  field_simp [gp U.lt U.right] at h4
  linarith only [h4]
end Orbit
end PL01.Family.PG.Transfer
