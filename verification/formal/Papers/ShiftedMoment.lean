import Papers.MomentAxes
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

open intervalIntegral

def jPrimitive (t u : ℝ) := (u*sin t-sin u*sin (t-u))/2
def sPrimitive (x u : ℝ) :=
  sin x*(1-cos (u-x))+cos x*delta (u-x)

lemma jp_der (t u : ℝ) : HasDerivAt (jPrimitive t) (sin u*cos (t-u)) u := by
  have hi := hasDerivAt_id' u
  convert ((hi.mul_const (sin t)).sub ((hasDerivAt_sin u).mul
    (hi.const_sub t).sin)).div_const 2 using 1 <;> try rfl
  have hh := sin_add u (t-u)
  rw [add_sub_cancel] at hh
  linarith only [hh]

lemma sp_der (x u : ℝ) : HasDerivAt (sPrimitive x) (tangent x u*sin (u-x)) u := by
  have hi := (hasDerivAt_id' u).sub_const x
  convert ((hi.cos.const_sub 1).const_mul (sin x)).add
    (((delta_der _).comp u hi).const_mul (cos x)) using 1 <;> try rfl
  unfold tangent
  ring

lemma jp_end (θ x : ℝ) :
    jPrimitive (θ+x) (θ-x)-jPrimitive (θ+x) x=J0 θ x := by
  have h := sin_add_sin θ (θ-2*x)
  rw [show (θ+(θ-2*x))/2=θ-x by ring,show (θ-(θ-2*x))/2=x by ring] at h
  rw [jPrimitive,jPrimitive,J0,add_sub_cancel_right,
    show θ+x-(θ-x)=2*x by ring,sin_two_mul]
  linarith only [congrArg (sin x*·) h]

namespace Wing
variable (A : Wing θ x κ)
include A

lemma J_le : J0 θ x≤cos (θ+x)*denominator κ x (θ-x)+sin (θ+x)*numerator κ x (θ-x) := by
  have hn := increasing (g:=fun v => cos (θ+x)*denominator κ x v+sin (θ+x)*numerator κ x v
      -jPrimitive (θ+x) v)
    (g':=fun v => cos (θ+x)*(B κ x v*cos v)+sin (θ+x)*(B κ x v*sin v)-sin v*cos (θ+x-v))
    A.span.le (fun v _ => (((den_der κ x v).const_mul _).add
      ((num_der κ x v).const_mul _)).sub (jp_der _ _))
    (fun v hv => by
      have hc : 0 ≤ cos (θ+x-v) := cos_nonneg_of_mem_Icc ⟨by
        linarith [hv.2,A.hx,pi_pos],by linarith [hv.1,A.H.2]⟩
      have hp := mul_nonneg (sub_nonneg.mpr (A.B_lo hv)) hc
      rw [cos_sub] at hp ⊢
      linarith only [hp])
  rw [den_zero,num_zero] at hn
  linarith only [hn,jp_end θ x]

lemma Sl_ge :
    numerator κ x (θ-x)*cos x-denominator κ x (θ-x)*sin x≤Sl θ x := by
  have hn := increasing (g:=fun v => sPrimitive x v-(numerator κ x v*cos x-denominator κ x v*sin x))
    (g':=fun v => tangent x v*sin (v-x)-(B κ x v*sin v*cos x-B κ x v*cos v*sin x))
    A.span.le (fun v _ => (sp_der _ v).sub (((num_der κ x v).mul_const _).sub
      ((den_der κ x v).mul_const _)))
    (fun v hv => by
      have hs := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hv.1)
        (by linarith [hv.2,A.hx,A.H.lt])
      have hp := mul_nonneg (sub_nonneg.mpr (A.B_hi hv)) hs
      rw [sin_sub] at hp ⊢
      linarith only [hp])
  rw [den_zero,num_zero,show sPrimitive x x=0 by simp [sPrimitive,delta],
    show sPrimitive x (θ-x)=Sl θ x by rw [sPrimitive,Sl,show θ-x-x=θ-2*x by ring]] at hn
  linarith only [hn]

end Wing
end PL01.Family.Relative.Threshold
