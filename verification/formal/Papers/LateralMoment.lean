import Papers.ArcLengths
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Relative.ScalePath
variable {p ℓ h α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

variable {κ' : Param}
open Threshold

namespace Orbit
variable (O : Orbit κ κ' b d r h e)

include O in
lemma e_end : b*(r+e*d)=r-e := by
  linarith only [O.pay,congrArg (e*·) O.step]
lemma J_total :
    lam κ'*(cos (O.C.sumAng+O.ref)*O.normalizer+sin (O.C.sumAng+O.ref)*O.axial)=
      κ.m*(r-e-O.C.z*O.σ*(h-1))*cos O.ref := by
  rw [cos_add,sin_add,O.angle,← σ,O.ref_tan,mul_add,mul_left_comm (lam κ'),
    O.normal_val,mul_left_comm (lam κ'),O.axial_val,O.L.m]
  linear_combination κ.m*cos O.ref*O.e_end +
    b*κ.m*r*cos O.ref*O.sumsq - κ.m*O.C.z*O.σ*cos O.ref*O.step

lemma J_bound (hm : 0<κ.m) :
    lam κ'*J0 O.C.sumAng O.ref ≤ sin O.C.sumAng*sin O.ref := by
  have H := O.wing hm
  refine (mul_le_mul_of_nonneg_left H.J_le H.pos.le).trans ?_
  change lam κ'*(cos _*O.normalizer+sin _*O.axial)≤O.σ*sin O.ref
  rw [O.J_total,O.ref_tan]
  have h1 := O.stat₃
  rw [O.k_eq] at h1
  have h2 : 0<r-e := by rw [← O.e_end];exact mul_pos O.L.pos O.β_pos
  have h3 := mul_le_mul_of_nonneg_right (κ.hm.trans κ.half) h2.le
  linarith only [congrArg (· * cos O.ref) h1,mul_le_mul_of_nonneg_right h3 H.cx.le]

lemma normal_cmp (hm : 0<κ.m) :
    1/(1+O.C.z/O.C.v) ≤ cos O.ref*sin O.outAng/O.σ := by
  have H := O.wing hm
  have hv : 0<O.C.v := O.hz.trans O.C.later
  have h1 := H.swing (right_mem_Icc.mpr H.span.le)
  change Threshold.B κ' O.ref O.outAng*cos O.outAng ≤ U κ' O.ref O.outAng*sin O.outAng at h1
  rw [O.B_fin,O.U_fin,mul_comm O.C.v,mul_assoc] at h1
  have h2 := le_of_mul_le_mul_left h1 (div_pos O.C.rpos (Mpos _))
  have hs : O.σ=sin O.outAng*cos O.ref+cos O.outAng*sin O.ref := by
    rw [← sin_add,outAng,sub_add_cancel];rfl
  rw [O.ref_tan] at hs
  rw [div_le_div_iff₀ (add_pos zero_lt_one (div_pos O.hz hv)) O.spos]
  apply le_of_mul_le_mul_left _ hv
  rw [one_mul,mul_left_comm O.C.v,mul_add O.C.v,mul_div_cancel₀ _ hv.ne']
  linarith only [congrArg (O.C.v*·) hs,
    mul_le_mul_of_nonneg_left h2 (mul_pos O.hz H.cx).le]

end Orbit

end Relative.ScalePath
end PL01.Family
