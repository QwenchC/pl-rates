import Papers.ShieldSize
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
namespace Arena.Small
variable {f : Arena E q ε ω R} (h : f.Small z)
include h

lemma ax : ⟪f.A,z⟫=0 := h.1
lemma bx : |⟪f.B,z⟫| ≤ ε := h.2.1
lemma cx : |⟪f.C,z⟫| ≤ ε := h.2.2.1
lemma dx : |⟪f.D,z⟫| ≤ ε := h.2.2.2
lemma n : |⟪f.n,z⟫| ≤ 2*ε := by
  rw [Frame.n,inner_add_left,real_inner_smul_left,inner_sub_left,h.ax,zero_sub]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_of_nonneg (one_div_nonneg.mpr f.h.m.le)]
  linarith only [mul_le_mul f.m4 h.bx (abs_nonneg _) (by norm_num),h.dx,f.law.ep]
lemma w : |⟪f.w,z⟫| ≤ ε := by
  rw [Frame.w,inner_sub_left,real_inner_smul_left,real_inner_smul_left]
  have hc : (0:ℝ) ≤ (1/4)/q.x := by have := f.h.x;positivity
  have hb := div_nonneg f.h.ap.le f.h.m.le
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hb]
  linarith only [mul_le_mul_of_nonneg_left h.cx hc,mul_le_mul_of_nonneg_left h.bx hb,
    mul_le_mul_of_nonneg_right f.x4 f.law.ep.le,f.law.ep]

lemma T (hr : r ∈ Icc (0:ℝ) q.R) : |⟪f.T r,z⟫| ≤ 2*ε := by
  rw [Frame.T,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  apply (abs_add_le _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hr.1,abs_of_nonneg (sq_nonneg r)]
  linarith only [h.bx,mul_le_mul (hr.2.trans f.law.r) h.n (abs_nonneg _) (by norm_num),
    mul_le_mul (f.r2 hr) h.w (abs_nonneg _) (by norm_num),f.law.ep]

end Arena.Small

end Arc.Shield

end Coin.Trails
end PL01.Family
