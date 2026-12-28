import Papers.TrailArcNormal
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

namespace Arc
open Seeds
variable {q : Data} {s u y i j b x k : ℝ}
variable {Z : Set E}
namespace Frame
variable (f : Frame Z q)

lemma cross (hr : r ∈ Icc (0:ℝ) q.R) (z₀ : q.Root s u y) :
    s^2*u-(1-q.fc)*r ≤ ⟪f.grad s u y,f.T r⟫ := by
  have he : s^2*u*(1+q.α*r) ≤ q.R^2*q.cap*(1+q.α*q.R) := by
    have hv := add_le_add_right (mul_le_mul_of_nonneg_left hr.2 f.h.ap.le) 1
    have hn := f.h.ap
    have hp := hr.1
    exact mul_le_mul z₀.ub hv (by positivity) (mul_nonneg (sq_nonneg _) f.h.CP.le)
  have hm := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he f.h.m.le) hr.1
  have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z₀.where_s.2
    (mul_nonneg f.h.wp.le f.h.kp.le)) hr.1
  have hh := mul_nonneg (z₀.xnn f.h) (mul_nonneg (sq_nonneg r) (by norm_num : (0:ℝ) ≤ 1/4))
  rw [f.GT,Data.fc,Data.frac,Data.loss]
  simp only [div_eq_mul_inv] at hm hh ⊢
  linarith only [hm,hv,hh]

end Frame

end Arc

end Coin.Trails
end PL01.Family
