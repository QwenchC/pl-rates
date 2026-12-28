import Papers.PalmSmall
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

lemma small0 : f.Small 0 := by
  simpa only [Small,inner_zero_right,abs_zero] using
    (show (0:ℝ)=0 ∧ 0 ≤ ξ ∧ 0 ≤ ξ ∧ 0 ≤ ξ from ⟨rfl,f.law.xp.le,f.law.xp.le,f.law.xp.le⟩)

include f in
lemma grad_size (z₀ : q.Root s u y) :
    s^2*u/q.m ∈ Icc (0:ℝ) (1/100) ∧
    1+s^2*y/q.x ∈ Icc (0:ℝ) 1 ∧ W q.a*s ∈ Icc (0:ℝ) 1 := by
  have hp := f.r2 z₀.where_s
  refine ⟨⟨div_nonneg (mul_nonneg (sq_nonneg s) z₀.up_pos) f.h.m.le,?_⟩,
    ⟨z₀.xnn f.h,add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) z₀.where_y.2) f.h.x.le)⟩,
    ⟨mul_nonneg f.h.wp.le z₀.where_s.1,?_⟩⟩
  · rw [div_le_iff₀ f.h.m]
    linarith only [f.law.m.1,mul_le_mul hp (z₀.where_u.2.trans f.law.cap) z₀.up_pos (by norm_num)]
  linarith only [mul_le_mul f.law.W (z₀.where_s.2.trans f.law.r) z₀.where_s.1 (by norm_num)]

lemma grad3 (z₀ : q.Root s u y) (hz : f.Small z) : |⟪f.grad s u y,z⟫| ≤ 3*ξ := by
  obtain ⟨h₁,h₂,h₃⟩ := f.grad_size z₀
  rw [Frame.grad,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left]
  apply (abs_sub _ _).trans
  apply (add_le_add_left (abs_add_le _ _) _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg h₁.1,abs_of_nonneg h₂.1,abs_of_nonneg h₃.1]
  linarith only [mul_le_mul h₁.2 hz.bx (abs_nonneg _) (by norm_num),
    mul_le_mul h₂.2 hz.cx (abs_nonneg _) zero_le_one,
    mul_le_mul h₃.2 hz.dx (abs_nonneg _) zero_le_one,f.law.xp]

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family
