import Papers.TrailArcData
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
namespace Data.Good
variable (h : q.Good)
include h

lemma wp : 0<W q.a := by unfold W; linarith only [h.a]
lemma ap : 0<q.α := by unfold α; linarith only [h.a]
lemma kp : 0<q.κ := one_div_pos.mpr (mul_pos (by norm_num) h.wp)
lemma rp : 0<q.ρ := mul_pos h.m h.kp
lemma np : 0<q.nw := div_pos h.ap h.m
lemma wp2 : 0<q.ww := add_pos (div_pos (by norm_num) h.x) (div_pos (sq_pos_of_pos h.ap) h.m)
lemma CP : 0<q.cap := by
  have hx:=h.x
  have he:=h.delta
  unfold cap
  positivity
lemma qp : 0<q.Q := add_pos (div_pos (sq_pos_of_pos h.CP) h.m) (div_pos (by norm_num) h.x)
lemma wk : W q.a*q.κ=1/2 := by
  have hw := h.wp
  unfold κ;field_simp
lemma aw : q.a*W q.a=1+q.a := by unfold W; linarith only [h.sq]
lemma ak : (1+q.a)*q.κ/2=q.α := by
  rw [←h.aw,mul_assoc,h.wk,α]; ring
lemma cap_loss : q.fc ≤ 1 := by
  have hc:=h.CP
  have hr:=h.R
  have ha:=h.ap
  have hm:=h.m
  rw [fc,h.wk]
  linarith only [hr,show 0 ≤ q.cap*q.R^2*(1+q.α*q.R)/q.m by positivity]
lemma Hfc : q.H ≤ q.fc*q.R := by
  rw [h.level,bound]
  have hm := h.m
  have hr := h.R
  have hn := h.np
  have hw := h.wp2
  linarith only [h.g, mul_le_mul_of_nonneg_right h.rho hr.le,
    show 0 ≤ 2*q.m*q.R^2*(q.nw+q.R*q.ww) by positivity]
lemma HR : q.H ≤ q.R :=
  h.Hfc.trans ((mul_le_mul_of_nonneg_right h.cap_loss h.R.le).trans_eq (one_mul _))
lemma price : q.g < q.ρ*q.R := by
  have hm := h.m
  have hr := h.R
  have hn := h.np
  have hw := h.wp2
  have he := h.level
  unfold bound at he
  linarith only [h.H,he,
    show 0 ≤ 2*q.m*q.R^2*(q.nw+q.R*q.ww) by positivity,
    mul_nonneg (sub_nonneg.mpr h.cap_loss) hr.le]
lemma delta_range (hs : s ∈ Icc (0:ℝ) q.R) : q.frac s ∈ Icc (q.frac q.R) 1 := by
  constructor
  · exact sub_le_sub_left (div_le_div_of_nonneg_right (add_le_add hs.2
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2) h.ap.le)) h.m.le) _
  · exact sub_le_self _ (div_nonneg (add_nonneg hs.1 (mul_nonneg h.ap.le (sq_nonneg s))) h.m.le)
lemma frac_pos (hs : s ∈ Icc (0:ℝ) q.R) : 0<q.frac s := h.delta.trans_le (h.delta_range hs).1

end Data.Good

end Arc

end Coin.Trails
end PL01.Family
