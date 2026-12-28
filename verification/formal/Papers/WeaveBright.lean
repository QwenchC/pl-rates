import Papers.WeaveRate
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma first_gain (h : B.Room T c t) (hu : c≤1) :
    B.S t*(T t-t)≤B.back T c t-(T t-t) := by
  rw [le_sub_iff_add_le,Seed.back,le_div_iff₀ (sub_pos.mpr h.sl)]
  have hi : (1+B.S t)*(c-B.S t)≤1 := by
    have := h.hs
    linarith only [sq_nonneg (B.S t),
      mul_le_mul_of_nonneg_left hu (show 0≤1+B.S t by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr h.high)]

lemma second_gain (h : B.Room T c t) :
    B.S t*(lever B*(lever B*t*(1-t*T t)))≤B.j T t-lever B*(1-t*T t) := by
  rw [le_sub_iff_add_le,j,le_div_iff₀ (sub_pos.mpr h.angle)]
  have hi := mul_nonneg (sq_nonneg (lever B*t*B.S t)) (sub_nonneg.mpr h.low)
  linarith only [congrArg (fun x => (lever B*t*B.S t+1)*(1-t*T t)*x) (lv B),hi]

namespace Normal
variable (N : Normal B T t a d)
include N

lemma corr :
    rwgt ℓ t*pack t a (bright (B.z^2) ℓ (pmin ℓ) (t/B.z) a (ratio B)-
      Tile.part (B.z^2) ℓ (t/B.z) a (ratio B))=
      rwgt ℓ t*floorQ ℓ*(B.z*(T t-t)+lever B*t*(1-t*T t)) := by
  have hw := wpos (B.run.inside_arc N.mem)
  have ha := N.den
  rw [pack,bright,add_sub_cancel_left,rewrite_t,N.above,N.angle,ratio,
    show B.z*lever B*(t/B.z)=lever B*t by rw [mul_comm B.z, mul_assoc,arg]]
  change rwgt ℓ t*(floorQ ℓ*w t*a*_/(w t*a^2))=_
  field_simp

lemma clear_day (H : Scope B c) (ht : 0≤ t)
    (D : Row (B.z^2) ℓ (t/B.z) a (bright (B.z^2) ℓ (pmin ℓ) (t/B.z) a)) :
    (1-ℓ)*rwgt ℓ t≤B.U T t*(B.back T c t+B.j T t) := by
  have he := N.combine H D N.corr.le
  have h := N.within H
  have hu := h.hu
  have hs := h.hs
  have hk := lever_pos B
  have hv : rwgt ℓ t*floorQ ℓ≤lever B*B.U T t := by
    have h₀ := mul_le_mul_of_nonneg_left (H.field N.mem) h.hr.le
    rw [U,rv]
    linarith only [h₀,mul_nonneg hk.le (mul_nonneg hs h.pos)]
  have h₁ : B.z*(T t-t)+lever B*t*(1-t*T t)≤
      B.v*(T t-t)+lever B*t*(1-t*T t) :=
    add_le_add_left (mul_le_mul_of_nonneg_right B.hv
      (sub_nonneg.mpr h.high)) _
  have h₂ : 0≤B.z*(T t-t)+lever B*t*(1-t*T t) :=
    add_nonneg (mul_nonneg B.run.hz.le (sub_nonneg.mpr h.high))
      (mul_nonneg (mul_nonneg hk.le ht) (sub_nonneg.mpr h.low))
  have h₃ := mul_le_mul hv h₁ h₂ (mul_pos hk hu).le
  have h₄ := congrArg (fun x => x*(B.S t*B.U T t*(T t-t))) (lv B)
  unfold link at he
  linarith only [he,h₄,mul_le_mul_of_nonneg_left h₃ hs,
    mul_le_mul_of_nonneg_left (first_gain h H.hu) hu.le,
    mul_le_mul_of_nonneg_left (second_gain h) hu.le]
end Normal
end PL01.Family.PG.Transfer.Seed.Mirror.Weave
