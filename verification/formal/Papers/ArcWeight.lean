import Papers.CapRoot
import Papers.XiSearch
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

open intervalIntegral

def lam (κ : Param) := κ.m/κ.A
def B (κ : Param) (x u : ℝ) :=
  sin x*cos ((u-x)/κ.K)+κ.K*cos x*sin ((u-x)/κ.K)
def U (κ : Param) (x u : ℝ) :=
  cos x*cos ((u-x)/κ.K)-sin x/κ.K*sin ((u-x)/κ.K)
def tangent (x u : ℝ) := sin x+(u-x)*cos x
def err (x u : ℝ) := (u-x)^2*(u+2*x)/6

lemma B0 (κ : Param) (x : ℝ) : B κ x x=sin x := by simp [B]
lemma U0 (κ : Param) (x : ℝ) : U κ x x=cos x := by simp [U]
lemma Bder (κ : Param) (x u : ℝ) : HasDerivAt (B κ x) (U κ x u) u := by
  have hi := ((hasDerivAt_id' u).sub_const x).div_const κ.K
  convert (hi.cos.const_mul (sin x)).add (hi.sin.const_mul (κ.K*cos x)) using 1 <;> try rfl
  have hk := κ.Kpos
  unfold U
  field_simp
  ring
lemma Uder (κ : Param) (x u : ℝ) : HasDerivAt (U κ x) ((lam κ-1)*B κ x u) u := by
  have hi := ((hasDerivAt_id' u).sub_const x).div_const κ.K
  convert (hi.cos.const_mul (cos x)).sub (hi.sin.const_mul (sin x/κ.K)) using 1 <;> try rfl
  rw [show lam κ-1= -(1/κ.K^2) by
    have ha:=κ.Apos
    have hk:=κ.Kpos
    rw [lam];field_simp
    have h := κ.Krel
    unfold Param.A at *
    linarith only [h],B]
  have hk := κ.Kpos
  field_simp
  ring
lemma err_der (x u : ℝ) : HasDerivAt (err x) ((u^2-x^2)/2) u := by
  have h := hasDerivAt_id' u
  convert ((((h.sub_const x).pow 2).mul (h.add_const (2*x))).div_const 6) using 1 <;> try rfl
  norm_num
  ring

structure Wing (θ x : ℝ) (κ : Param) : Prop where
  H : Region θ
  hx : 0<x
  ht : x<θ/2
  hm : 0<κ.m

namespace Wing
variable (A : Wing θ x κ)
include A

lemma pos : 0<lam κ := div_pos A.hm κ.Apos
omit A in
lemma lt : lam κ<1 := by
  rw [lam,div_lt_one κ.Apos,Param.A]; linarith only [κ.ha]
lemma one : 1<κ.K := by
  have h : 1<κ.K^2 := by rw [κ.Ksq,Param.b,one_lt_div κ.ha,Param.A];linarith only [A.hm]
  nlinarith only [h,κ.Kpos]
lemma span : x<θ-x := by linarith only [A.ht]
lemma span' : θ-x<π/2 := (sub_lt_self θ A.hx).trans_le A.H.2
lemma range (hu : u∈Icc x (θ-x)) : u∈Ioo (0:ℝ) (π/2) := ⟨A.hx.trans_le hu.1,hu.2.trans_lt A.span'⟩
lemma sx : 0 < sin x := sin_pos_of_pos_of_lt_pi A.hx ((A.span.trans A.span').trans (by linarith [pi_pos]))
lemma cx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos,A.hx],A.span.trans A.span'⟩
lemma su (hu : u∈Icc x (θ-x)) : 0 < sin u :=
  sin_pos_of_pos_of_lt_pi (A.range hu).1 ((A.range hu).2.trans (by linarith [pi_pos]))
lemma cu (hu : u∈Icc x (θ-x)) : 0 < cos u :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos,(A.range hu).1],(A.range hu).2⟩

end Wing
end PL01.Family.Relative.Threshold
