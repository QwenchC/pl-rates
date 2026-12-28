import Papers.ArcBand
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

open intervalIntegral
namespace Wing
variable (A : Wing θ x κ)
include A

lemma U_approx (hu : u∈Icc x (θ-x)) : U κ x u-cos u≤lam κ*((u^2-x^2)/2) := by
  have hd (v : ℝ) : HasDerivAt (fun w => lam κ*(w^2/2)+cos w-U κ x w)
      (lam κ*v + -sin v - (lam κ-1)*B κ x v) v := by
    convert (((((hasDerivAt_id' v).pow 2).div_const 2).const_mul (lam κ)).add
      (hasDerivAt_cos v)).sub (Uder κ x v) using 1 <;> try rfl
    norm_num
  have hv := increasing hu.1 (fun v _ => hd v) (fun v hv => by
    have he : v∈Icc x (θ-x) := ⟨hv.1,hv.2.trans hu.2⟩
    linarith only [mul_le_mul_of_nonneg_left (A.B_le he) A.pos.le,A.B_lo he])
  rw [U0] at hv
  linarith only [hv]

lemma B_approx (hu : u∈Icc x (θ-x)) : B κ x u-sin u≤lam κ*err x u := by
  have hv := increasing (g:=fun v => lam κ*err x v+sin v-B κ x v)
    (g':=fun v => lam κ*((v^2-x^2)/2)+cos v-U κ x v) hu.1
    (fun v _ => (((err_der x v).const_mul _).add (hasDerivAt_sin v)).sub (Bder κ x v))
    (fun v hv => by linarith only [A.U_approx (show v∈Icc x (θ-x) from ⟨hv.1,hv.2.trans hu.2⟩)])
  rw [B0,show err x x=0 by simp [err]] at hv
  linarith only [hv]
lemma err_le (hu : u∈Icc x (θ-x)) : err x u ≤ 4 := by
  have h : u<2 := by linarith only [(A.range hu).2,pi_lt_d2]
  have h1 : (u-x)^2 ≤ 4 := by nlinarith only [hu.1,A.hx,h]
  have h2 : u+2*x ≤ 6 := by linarith only [h,hu.1]
  have h3 : 0≤u+2*x := by linarith only [hu.1,A.hx]
  unfold err
  linarith only [mul_le_mul h1 h2 h3 (by norm_num)]
lemma bounded_error (hu : u∈Icc x (θ-x)) : |B κ x u-sin u|≤4*lam κ := by
  rw [abs_of_nonneg (sub_nonneg.mpr (A.B_lo hu)),mul_comm]
  exact (A.B_approx hu).trans (mul_le_mul_of_nonneg_left (A.err_le hu) A.pos.le)

end Wing
end PL01.Family.Relative.Threshold
