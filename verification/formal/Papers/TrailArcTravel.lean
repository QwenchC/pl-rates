import Papers.TrailArcDirection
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

lemma Tmove (hi : t ∈ Icc (0:ℝ) q.H) (hr : r ∈ Icc (0:ℝ) q.R) :
    ⟪f.T r,f.move t⟫ ≤ 0 := by
  rw [move,bend,f.Ttri]
  have ha := mul_le_mul_of_nonneg_left (f.h.delta_range hr).1 f.h.b.le
  rw [f.h.mass] at ha
  have hb := mul_le_mul hi.2 (div_le_div_of_nonneg_right hr.2 f.h.m.le)
    (div_nonneg hr.1 f.h.m.le) f.h.H.le
  have hc := mul_le_mul (sub_le_self q.H hi.1) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1 hr.2 2) (by norm_num : (0:ℝ) ≤ 1/4))
    f.h.x.le) (by have := f.h.x;positivity) f.h.H.le
  linarith only [ha,hb,hc]
lemma Gmove (hi : t ∈ Icc (0:ℝ) q.H) (z₀ : q.Root s u y) :
    ⟪f.grad s u y,f.move t⟫ ≤ q.H-t := by
  rw [move,bend,f.Gtri]
  have hv := mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg s) z₀.up_pos) f.h.m.le) f.h.b.le
  have hu := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) z₀.where_y.2) f.h.x.le)
    (sub_nonneg.mpr hi.2)
  linarith only [hv,hu]

end Frame

end Arc

end Coin.Trails
end PL01.Family
