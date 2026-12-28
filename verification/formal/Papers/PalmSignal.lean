import Papers.PalmEither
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
namespace Haven
variable (f : Haven E q ε ξ ω R)

variable {ν : ℝ}

lemma transverse (hr : r ∈ Icc (0:ℝ) q.R) : 1 ≤ ‖across f.A (f.T r)‖ := by
  have hh := (abs_le.mp (abs_real_inner_le_norm f.B (across f.A (f.T r)))).2
  rw [across,inner_sub_right,real_inner_smul_right,f.axes.ba,mul_zero,sub_zero,f.dotB,
    Data.loss] at hh
  have he := mul_le_mul_of_nonneg_right f.B3 (norm_nonneg (across f.A (f.T r)))
  unfold across at he ⊢
  linarith only [he,hh,hr.2,f.law.r,f.law.m.1,f.r2 hr,
    mul_le_of_le_one_left (sq_nonneg r) f.law.α]

lemma tiny_T (hr : r ∈ Icc (0:ℝ) q.R)
    (hs : Narrow f ν V) (ho : ⟪f.A,V⟫=0) (hp : 0 ≤ ν) : Tiny (2*ν) (f.T r) V := by
  have hv := mul_nonneg hp (norm_nonneg V)
  have hh : |⟪f.n,V⟫| ≤ 2*(ν*‖V‖) := by
    rw [Frame.n,inner_add_left,real_inner_smul_left,inner_sub_left,ho,zero_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_neg,abs_of_nonneg (one_div_nonneg.mpr f.h.m.le)]
    have he : |⟪f.B,V⟫| ≤ ν*‖V‖ := hs.1
    have hd : |⟪f.D,V⟫| ≤ ν*‖V‖ := hs.2.2
    linarith only [mul_le_mul f.m4 he (abs_nonneg _) (by norm_num),hd,hv]
  have hw : |⟪f.w,V⟫| ≤ ν*‖V‖ := by
    rw [Frame.w,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    have hc : (0:ℝ) ≤ (1/4)/q.x := by have := f.h.x;positivity
    have hb := div_nonneg f.h.ap.le f.h.m.le
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hb]
    have h₁ : |⟪f.C,V⟫| ≤ ν*‖V‖ := hs.2.1
    have h₂ : |⟪f.B,V⟫| ≤ ν*‖V‖ := hs.1
    linarith only [mul_le_mul_of_nonneg_left h₁ hc,mul_le_mul_of_nonneg_left h₂ hb,
      mul_le_mul_of_nonneg_right f.x4 hv,hv]
  rw [Tiny,Frame.T,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hr.1,abs_of_nonneg (sq_nonneg r)]
  linarith only [show |⟪f.B,V⟫| ≤ ν*‖V‖ from hs.1,
    mul_le_mul (hr.2.trans f.law.r) hh (abs_nonneg _) (by norm_num),
    mul_le_mul (f.r2 hr) hw (abs_nonneg _) (by norm_num),hv]

lemma tiny_G (z₀ : q.Root s u y) (hs : Narrow f ν V) (hp : 0 ≤ ν) :
    Tiny (3*ν) (f.grad s u y) V := by
  obtain ⟨h₁,h₂,h₃⟩ := f.grad_size z₀
  obtain ⟨hb,hc,hd⟩ := hs
  unfold Tiny at hb hc hd ⊢
  rw [Frame.grad,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg h₁.1,abs_of_nonneg h₂.1,abs_of_nonneg h₃.1]
  linarith only [mul_le_mul h₁.2 hb (abs_nonneg _) (by norm_num),
    mul_le_mul h₂.2 hc (abs_nonneg _) zero_le_one,
    mul_le_mul h₃.2 hd (abs_nonneg _) zero_le_one,mul_nonneg hp (norm_nonneg V)]

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family
