import Papers.MomentBaseline
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

open intervalIntegral

def penalty (θ x u : ℝ) :=
  let m := θ/2-x
  let v := u-x
  v^5/15+(3*x-m)*v^4/12-m*x*v^3/3

lemma penalty_der (θ x u : ℝ) :
    HasDerivAt (penalty θ x) (2*(u-θ/2)*err x u) u := by
  have hi := (hasDerivAt_id' u).sub_const x
  let m := θ/2-x
  convert (((hi.pow 5).div_const 15).add (((hi.pow 4).const_mul (3*x-m)).div_const 12)).sub
    (((hi.pow 3).const_mul (m*x)).div_const 3) using 1 <;> try rfl
  norm_num [m,err]
  ring
lemma penalty_eq (θ x : ℝ) : penalty θ x (θ-x)-penalty θ x (θ/2)=K0 θ x := by
  unfold penalty K0
  ring

namespace Wing
variable (A : Wing θ x κ)
include A

lemma left_gap : balance κ θ x x ≤ balance κ θ x (θ/2) := by
  apply increasing A.ht.le (fun u _ => balance_der κ θ x u)
  intro u hu
  have h : u≤θ-x := by linarith only [hu.2,A.ht]
  exact mul_nonneg (sub_nonneg.mpr (A.B_lo ⟨hu.1,h⟩))
    (A.H.margin ⟨A.hx.le.trans hu.1,hu.2⟩).le

lemma right_gap :
    balance κ θ x (θ/2)+lam κ*penalty θ x (θ/2) ≤
      balance κ θ x (θ-x)+lam κ*penalty θ x (θ-x) := by
  have h : θ/2≤θ-x := by linarith only [A.ht]
  apply increasing h (fun u _ => (balance_der κ θ x u).fun_add
    ((penalty_der θ x u).const_mul (lam κ)))
  intro u hu
  have hv : u∈Icc x (θ-x) := ⟨A.ht.le.trans hu.1,hu.2⟩
  have h1 := mul_le_mul_of_nonneg_left (A.H.growth hu.1) (sub_nonneg.mpr (A.B_lo hv))
  have h2 := mul_le_mul_of_nonneg_left (A.B_approx hv) (mul_nonneg two_pos.le (sub_nonneg.mpr hu.1))
  linarith only [h1,h2]

lemma main : L0 θ x-lam κ*K0 θ x ≤ C θ*denominator κ x (θ-x)-numerator κ x (θ-x) := by
  have h := A.left_gap
  have k := A.right_gap
  unfold balance at h k
  rw [den_zero,num_zero] at h
  rw [← penalty_eq,← L_eq A.H]
  linarith only [h,k]

end Wing
end PL01.Family.Relative.Threshold
