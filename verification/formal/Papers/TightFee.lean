import Papers.TaylorFee
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Search
variable {p ℓ e h t r a b z d q u v w η α : ℝ} {κ κ' : Param} {I : Set ℝ}
  {F G G₁ : Smooth E} {x y y₂ V : E} {N : ℕ} {X : ℕ → E}

open ScalePath Saturated Choice

lemma scale_fee (hf : Strong F κ.lower) (v : E)
    (hv : Fee F y v=κ.n*‖DF F y v‖^2) (ht : t∈Icc (0:ℝ) 1) :
    Fee F y (t • v)≤t^2*Fee F y v := by
  let D := DF F y v
  let A := v-κ.n • D
  have hi (u : ℝ) : (1-κ.lower)*‖u • κ.n • D‖^2=u^2*κ.n*‖D‖^2 := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
    linarith only [congrArg (fun a => u^2*a*‖D‖^2) (n_inv κ)]
  have hl := fee_upper F y hf A v
  rw [hv,show A-v= -(κ.n • D) by unfold A;abel,inner_neg_right,
    real_inner_smul_right,show ⟪DF F y v,D⟫=‖D‖^2 from real_inner_self_eq_norm_sq D,norm_neg] at hl
  have h0 := hi 1
  rw [one_smul,one_pow,one_mul] at h0
  rw [h0] at hl
  have hm := interpolate_fee F y A (by unfold D at *;linarith only [hl]) ht
  have hD : DF F y (t • A)=0 := norm_eq_zero.mp (by
    have h := (fee_nn F y hf (t • A)).trans hm
    nlinarith only [nonpos_of_mul_nonpos_right h κ.npos,norm_nonneg (DF F y (t • A))])
  have hu := fee_upper F y hf (t • v) (t • A)
  rw [hD,inner_zero_left,← smul_sub,show v-A=κ.n • D by unfold A;abel,hi] at hu
  rw [hv]
  unfold D at hu
  linarith only [hu,hm]

lemma fixed_interior (hf : Strong F κ.lower)
    (hm : ⟪F.g y,x-y⟫=0)
    (hg : 2*(F.f x-F.f y)=‖x-y‖^2-κ.n*‖Displacement F x y‖^2)
    (ht : t∈Icc (0:ℝ) 1) :
    t^2*(F.f x-F.f y)≤F.f (y+t • (x-y))-F.f y := by
  have h0 : Fee F y (x-y)=κ.n*‖DF F y (x-y)‖^2 := by
    rw [Fee,DF,add_sub_cancel,hm,show F.g y+(x-y)-F.g x= -Displacement F x y by
      unfold Displacement;abel,norm_neg]
    linarith only [hg]
  have hu := scale_fee hf _ h0 ht
  rw [Fee,Fee,real_inner_smul_right,hm,add_sub_cancel,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hu
  linarith only [hu]

end Relative.Search
end PL01.Family
