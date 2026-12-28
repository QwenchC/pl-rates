import Papers.TrailArcCharges
import Papers.TrailArcShift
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
namespace Frame.Contact
variable {f : Frame Z q} (h : f.Contact l i r)
include h

lemma linear_cost :
    (q.ρ-q.fc)*(1-i)*r ≤ (1-q.fc)*q.R := by
  have hb : (1-i)*r ≤ q.R := by
    linarith only [h.where_r.2,mul_nonneg h.unit.1 h.where_r.1]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub f.h.rho le_rfl) (mul_nonneg h.i0 h.where_r.1)).trans
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr f.h.cap_loss))

lemma quadratic_cost :
    2*q.m*r*(q.α*i+(1-i)*r*(q.nw+r*q.ww)) ≤
      q.low*i+2*q.m*q.R^2*(q.nw+q.R*q.ww) := by
  have hm := f.h.m
  have hn := f.h.np
  have hw := f.h.wp2
  have ha := f.h.ap
  have hu := h.where_r.1
  have hv := h.where_r.2
  have hy := f.h.R
  have h₀ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 2*q.m*q.α)).trans f.h.low₂.le) h.unit.1
  have he := mul_le_mul (pow_le_pow_left₀ hu hv 2)
    (add_le_add_right (mul_le_mul_of_nonneg_right hv hw.le) q.nw)
    (by positivity) (sq_nonneg q.R)
  have hz := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*q.m)
  have hj := mul_nonneg h.unit.1 (by positivity : 0 ≤ 2*q.m*r^2*(q.nw+r*q.ww))
  linarith only [h₀,hz,hj]

theorem slack (z₀ : q.Root s u y) :
    q.H ≤ f.revenue l i r-aff (origin f.A) (f.atY l i r)+
      (f.revenue l i r-aff (f.exit s u y) (f.atY l i r)) := by
  have hc := h.DC z₀
  have hd := h.DA
  have he := mul_le_mul_of_nonneg_right
    f.h.cap_loss f.h.R.le
  have hl := mul_le_mul_of_nonneg_right (show q.fc*q.R ≤ q.low from
    he.trans ((one_mul _).le.trans f.h.low₁.le)) h.unit.1
  rcases h.unit.2.eq_or_lt with hi|hi
  · subst i
    linarith only [hc,h.left,f.h.HR,f.h.low₁]
  rcases h.where_r.2.eq_or_lt with hr|hr
  · subst r
    linarith only [hc,h.left,f.h.Hfc,hl]
  rw [f.shift] at hd
  rw [f.h.level,Data.bound]
  linarith only [hd,hc,h.linear_cost,h.quadratic_cost,
    mul_nonneg f.h.m.le (h.safe hi hr)]

end Frame.Contact

end Arc

end Coin.Trails
end PL01.Family
