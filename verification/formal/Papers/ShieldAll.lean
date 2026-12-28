import Papers.ShieldSlack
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
namespace Arena.Site
variable {f : Arena E q ε ω R} (h : f.Site Y i r)
include h

lemma linear_cost (hj₀ : j ∈ Icc (0:ℝ) 1) :
    (q.ρ-q.fc)*(1-j)*r ≤ (1-q.fc)*q.R := by
  have hb : (1-j)*r ≤ q.R := by
    linarith only [h.range.2,mul_nonneg hj₀.1 h.range.1]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_right (sub_le_sub f.h.rho le_rfl) (mul_nonneg (sub_nonneg.mpr hj₀.2) h.range.1)).trans
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr f.h.cap_loss))

lemma quadratic_cost (hj₀ : j ∈ Icc (0:ℝ) 1) :
    2*q.m*r*(q.α*j+(1-j)*r*(q.nw+r*q.ww)) ≤
      q.low*j+2*q.m*q.R^2*(q.nw+q.R*q.ww) := by
  have hm := f.h.m
  have hn := f.h.np
  have hw := f.h.wp2
  have ha := f.h.ap
  have hu := h.range.1
  have hv := h.range.2
  have hy := f.h.R
  have h₀ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 2*q.m*q.α)).trans f.h.low₂.le) hj₀.1
  have he := mul_le_mul (pow_le_pow_left₀ hu hv 2)
    (add_le_add_right (mul_le_mul_of_nonneg_right hv hw.le) q.nw)
    (by positivity) (sq_nonneg q.R)
  have hz := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*q.m)
  have hj := mul_nonneg hj₀.1 (by positivity : 0 ≤ 2*q.m*r^2*(q.nw+r*q.ww))
  linarith only [h₀,hz,hj]


lemma budget (hz : f.Small z) (hY : Y=f.atY l j r+z) (hi : i < 1) (hr : r < q.R) :
    -3*ε ≤ f.toFrame.slope r (f.atY l j r) := by
  have he := h.sign hi hr
  rw [hY,tilt,Frame.slope,add_sub_right_comm,inner_add_right,inner_add_right] at he
  rw [Frame.slope]
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hz.w).2 h.range.1
  linarith only [he,hu,(abs_le.mp hz.n).2,
    mul_le_mul_of_nonneg_right (h.range.2.trans f.law.r) f.law.ep.le,f.law.ep]

theorem slack (z₀ : q.Root s u y) :
    Hmin q ε ≤ f.pay Y i r-aff (origin f.A) Y+(f.pay Y i r-aff (f.bill s u y) Y) := by
  obtain ⟨l,j,z,hj,hi,hz,hY⟩ := h.form
  have hc := h.DC hz hY hj z₀
  have hd := h.DA
  have he := mul_le_mul_of_nonneg_right f.h.cap_loss f.h.R.le
  have hl := mul_le_mul_of_nonneg_right (show q.fc*q.R ≤ q.low from
    he.trans ((one_mul _).le.trans f.h.low₁.le)) hj.1
  rw [Hmin]
  rcases hj.2.eq_or_lt with hj'|hj'
  · subst j
    linarith only [hc,h.left,f.h.HR,f.h.low₁,f.law.ep]
  rcases h.range.2.eq_or_lt with hr|hr
  · subst r
    linarith only [hc,h.left,f.h.Hfc,hl,f.law.ep]
  have hb : ⟪f.A-f.B,Y-f.center⟫=⟪f.A-f.B,f.atY l j r-f.center⟫-⟪f.B,z⟫ := by
    rw [hY,add_sub_right_comm,inner_add_right,inner_sub_left f.A f.B z,hz.ax];ring
  rw [hb,f.toFrame.shift] at hd
  rw [f.h.level,Data.bound]
  have hd' := mul_le_mul_of_nonneg_left (h.budget hz hY (hi hj') hr) f.h.m.le
  linarith only [hd,hc,h.linear_cost hj,h.quadratic_cost hj,hd',
    (abs_le.mp hz.bx).2,mul_le_mul_of_nonneg_right f.law.m.2 f.law.ep.le,f.law.ep]

end Arena.Site

end Arc.Shield

end Coin.Trails
end PL01.Family
