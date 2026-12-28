import Papers.TrailArcRectangle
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

namespace Data.Root
variable (h : q.Good) (r₁ : q.Root s u y)
include r₁
lemma up_pos : 0 ≤ u := by linarith only [r₁.where_u.1]
omit r₁ in
lemma ang (ht : q.Good) : (1+q.a)*(1/4)=q.a*(W q.a/4) := by rw [←ht.aw];ring
include h

lemma multiply : u*q.frac s=(1/4)*(1-s^2*y/q.x) :=
  (eq_div_iff (h.frac_pos r₁.where_s).ne').mp r₁.relation

omit h in
lemma ub : s^2*u ≤ q.R^2*q.cap :=
  mul_le_mul (pow_le_pow_left₀ r₁.where_s.1 r₁.where_s.2 2) r₁.where_u.2 r₁.up_pos (sq_nonneg _)

lemma xnn : 0 ≤ 1+s^2*y/q.x := by
  have hl := mul_le_mul_of_nonneg_left r₁.where_y.1 (sq_nonneg s)
  have hv : -1 ≤ s^2*y/q.x := (le_div_iff₀ h.x).mpr
    (by linarith only [h.ratio,hl,pow_le_pow_left₀ r₁.where_s.1 r₁.where_s.2 2])
  linarith only [hv]

lemma ustep : 1/4+(1/4)*s/q.m ≤ u := by
  have hm := r₁.multiply h
  rw [frac,loss] at hm
  have hu := mul_le_mul_of_nonneg_right r₁.where_u.1 r₁.where_s.1
  have he : (1/4)*s/q.m ≤ u*((s+q.α*s^2)/q.m) := by
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ h.m.le
    linarith only [hu,mul_nonneg r₁.up_pos (mul_nonneg h.ap.le (sq_nonneg s))]
  have ht := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) r₁.where_y.2) h.x.le
  linarith only [hm,he,ht]

lemma gain : 0 ≤ u+q.a*y := by
  have hv := mul_le_mul_of_nonneg_left (h.quad r₁.where_u r₁.where_y)
    (mul_nonneg h.a.le (sq_nonneg s))
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left r₁.where_s.2 h.a.le) h.qp.le) r₁.where_s.1
  have hn := mul_le_mul_of_nonneg_left h.positive.le r₁.where_s.1
  have hd := mul_le_mul_of_nonneg_left (r₁.ustep h) (add_nonneg zero_le_one h.a.le)
  have hu := r₁.fixed
  unfold rhs at hu
  have hg := congrArg (fun t : ℝ => q.a*t) hu
  simp only [div_eq_mul_inv] at hn hd
  linarith only [hg,hv,he,hn,hd,ang h]
end Data.Root

end Arc

end Coin.Trails
end PL01.Family
