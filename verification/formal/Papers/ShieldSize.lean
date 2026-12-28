import Papers.ShieldArena
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
namespace Arena
variable (f : Arena E q ε ω R)

lemma A3 : ‖f.A‖ ≤ 3 := by
  have h:=f.axes.aa
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith only [h,f.law.x.2]
lemma B3 : ‖f.B‖ ≤ 3 := by
  have h:=f.axes.bb
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith only [h,f.law.m.2]
lemma C3 : ‖f.C‖ ≤ 3 := by
  have h:=f.axes.cc
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith only [h,f.law.x.2]
lemma D1 : ‖f.D‖ ≤ 1 := by
  have h:=f.dd
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith only [h,f.law.κ.2]
include f in
lemma m4 : 1/q.m ≤ 1/4 := (div_le_div_of_nonneg_left zero_le_one (by norm_num) f.law.m.1)
include f in
lemma x4 : (1/4)/q.x+q.α/q.m ≤ 1/3 := by
  have h₁ : (1/4)/q.x ≤ 1/24 := (div_le_iff₀ f.h.x).mpr (by linarith only [f.law.x.1])
  have h₂ : q.α/q.m ≤ 1/4 := (div_le_iff₀ f.h.m).mpr (by linarith only [f.law.m.1,f.law.α])
  linarith only [h₁,h₂]
lemma n3 : ‖f.n‖ ≤ 3 := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (one_div_nonneg.mpr f.h.m.le)]
  have hh : ‖f.A-f.B‖ ≤ 6 := (norm_sub_le _ _).trans (by linarith only [f.A3,f.B3])
  linarith only [f.D1,mul_le_mul f.m4 hh (norm_nonneg _) (by norm_num)]
lemma w1 : ‖f.w‖ ≤ 1 := by
  apply (norm_sub_le _ _).trans
  have hc : (0:ℝ) ≤ (1/4)/q.x := by have := f.h.x;positivity
  have hb := div_nonneg f.h.ap.le f.h.m.le
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hc,abs_of_nonneg hb]
  linarith only [f.x4,mul_le_mul_of_nonneg_left f.C3 hc,mul_le_mul_of_nonneg_left f.B3 hb]
include f in
lemma r2 (hr : r ∈ Icc (0:ℝ) q.R) : r^2 ≤ 1/100 := by
  linarith only [pow_le_pow_left₀ hr.1 (hr.2.trans f.law.r) 2]
lemma T4 (hr : r ∈ Icc (0:ℝ) q.R) : ‖f.T r‖ ≤ 4 := by
  rw [Frame.T]
  apply (norm_add_le _ _).trans
  apply (add_le_add_left (norm_add_le _ _) _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hr.1,abs_of_nonneg (sq_nonneg _)]
  linarith only [f.B3, mul_le_mul (hr.2.trans f.law.r) f.n3 (norm_nonneg _) (by norm_num),
    mul_le_mul (f.r2 hr) f.w1 (norm_nonneg _) (by norm_num)]
lemma mix4 (hi : i ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) q.R) :
    ‖f.mix i r‖ ≤ 4 := by
  rw [Frame.mix]
  apply (norm_add_le _ _).trans
  have hj := sub_nonneg.mpr hi.2
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hi.1,abs_of_nonneg hj]
  linarith only [mul_le_mul_of_nonneg_left f.A3 hi.1,mul_le_mul_of_nonneg_left (f.T4 hr) hj,hi.1]

end Arena

end Arc.Shield

end Coin.Trails
end PL01.Family
