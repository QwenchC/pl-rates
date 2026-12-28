import Papers.XiUpper
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

open intervalIntegral

lemma ns_int (x y : ℝ) : (∫ u in x..y, sin u*sin u)=ns y-ns x :=
  integral_eq_sub_of_hasDerivAt (fun u _ => ns_der u)
    ((continuous_sin.mul continuous_sin).intervalIntegrable _ _)
lemma ds_int (x y : ℝ) : (∫ u in x..y, sin u*cos u)=ds y-ds x :=
  integral_eq_sub_of_hasDerivAt (fun u _ => ds_der u)
    ((continuous_sin.mul continuous_cos).intervalIntegrable _ _)

namespace Wing
variable (A : Wing θ x κ)
include A

lemma error (g : ℝ → ℝ) (hg : Continuous g) (hb : ∀ t, |g t|≤1) :
    |(∫ u in x..θ-x,B κ x u*g u)-(∫ u in x..θ-x,sin u*g u)| ≤ 8*lam κ := by
  rw [← integral_sub (f:=fun u => B κ x u*g u) (g:=fun u => sin u*g u) (((Bcont κ x).mul hg).intervalIntegrable _ _)
    ((continuous_sin.mul hg).intervalIntegrable _ _),← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le_const (C:=4*lam κ) ?_)
  · have h : |θ-x-x|≤2 := by
      rw [abs_of_pos (sub_pos.mpr A.span)]
      linarith only [A.H.2,A.hx,pi_lt_d2]
    linarith only [mul_le_mul_of_nonneg_left h A.pos.le]
  intro t ht
  rw [uIoc_of_le A.span.le] at ht
  rw [Real.norm_eq_abs,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hb t)).trans (A.bounded_error ⟨ht.1.le,ht.2⟩)
lemma num_error :
    |numerator κ x (θ-x)-(ns (θ-x)-ns x)| ≤ 8*lam κ := by
  rw [← ns_int]
  exact A.error sin continuous_sin abs_sin_le_one
lemma den_error :
    |denominator κ x (θ-x)-(ds (θ-x)-ds x)| ≤ 8*lam κ := by
  rw [← ds_int]
  exact A.error cos continuous_cos abs_cos_le_one

end Wing
end PL01.Family.Relative.Threshold
