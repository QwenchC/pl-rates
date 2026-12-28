import Papers.ShiftedMoment
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

open intervalIntegral

def ns (x : ℝ) := (x-sin x*cos x)/2
def ds (x : ℝ) := sin x^2/2
def balance (κ : Param) (θ x u : ℝ) :=
  C θ*(denominator κ x u-ds u)-(numerator κ x u-ns u)

lemma ns_der (u : ℝ) : HasDerivAt ns (sin u*sin u) u := by
  convert ((hasDerivAt_id' u).sub
    ((hasDerivAt_sin u).mul (hasDerivAt_cos u))).div_const 2 using 1 <;> try rfl
  linarith only [sin_sq_add_cos_sq u]
lemma ds_der (u : ℝ) : HasDerivAt ds (sin u*cos u) u := by
  convert ((hasDerivAt_sin u).pow 2).div_const 2 using 1 <;> try rfl
  norm_num
  ring

lemma balance_der (κ : Param) (θ x u : ℝ) : HasDerivAt (balance κ θ x)
    ((B κ x u-sin u)*(C θ*cos u-sin u)) u := by
  convert (((den_der κ x u).sub (ds_der u)).const_mul (C θ)).sub
    ((num_der κ x u).sub (ns_der u)) using 1 <;> try rfl
  ring

lemma ns_sub (θ x : ℝ) :
    ns (θ-x)-ns x=((θ-2*x)-sin (θ-2*x)*cos θ)/2 := by
  have h := sin_sub_sin (2*(θ-x)) (2*x)
  rw [show (2*(θ-x)-2*x)/2=θ-2*x by ring,show (2*(θ-x)+2*x)/2=θ by ring,
    sin_two_mul,sin_two_mul] at h
  unfold ns
  linarith only [h]

lemma ds_sub (θ x : ℝ) :
    ds (θ-x)-ds x=sin θ*sin (θ-2*x)/2 := by
  have h := cos_sub_cos (2*(θ-x)) (2*x)
  rw [show (2*(θ-x)-2*x)/2=θ-2*x by ring,show (2*(θ-x)+2*x)/2=θ by ring,
    cos_two_mul,cos_two_mul] at h
  unfold ds
  linarith only [h,sin_sq_add_cos_sq (θ-x),sin_sq_add_cos_sq x]

lemma L_eq (H : Region θ) :
    C θ*(ds (θ-x)-ds x)-(ns (θ-x)-ns x)=L0 θ x := by
  have h := H.s
  rw [ns_sub,ds_sub,C,L0]
  field_simp
  ring

end PL01.Family.Relative.Threshold
