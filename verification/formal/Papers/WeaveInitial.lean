import Papers.WeaveSetup
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma left_id (B : Seed p ℓ β L) :
    n ℓ B.z*B.S (-B.z)+B.z*origin B=1-β := by
  have h := B.first
  rw [Q] at h
  unfold n origin P
  linear_combination h

lemma left_sum (B : Seed p ℓ β L) :
    (B.z+lever B)*origin B+n ℓ B.z*B.S (-B.z)=1-ℓ := by
  rw [add_mul,show lever B*origin B=β-ℓ by
    rw [origin,B.second,mul_left_comm,lv,mul_one]]
  linarith only [left_id B]

lemma zq (D : B.Radial) : B.z*n ℓ B.z*B.S (-B.z)≤w B.z*origin B := by
  have h := left_sum B
  have hh := congrArg (fun v => B.z*v) h
  have H := rz D
  unfold ratio at H
  rw [w]
  linarith only [hh,congrArg (fun v => v*origin B) H,origin_ge (Or.inl D)]

lemma βhalf (D : B.Radial) : 1/2≤β := by
  have hq := B.run.end_Q
  rw [B.first,Q,D.endF] at hq
  have hx := B.first
  rw [Q] at hx
  have h₁ := mul_le_mul_of_nonneg_right B.hl.le (show 0≤1-β by linarith only [B.high])
  linarith only [h₁,hq,D.stopX,congrArg (fun x => L*x) hx]

lemma xp (ℓ q : ℝ) (hq : 0≤q) : q≤width ℓ q := by
  have h : ℓ≤pmin ℓ := le_max_left _ _
  unfold width Tile.bias
  linarith only [mul_le_mul_of_nonneg_left h hq]

lemma stress (D : B.Radial) :
    (1-3/2*(ℓ-pmin ℓ))*(1-β)≤β-ℓ := by
  rcases le_total ℓ 0 with h|h
  · rw [pmin,max_eq_right h]
    linarith only [βhalf D,h,mul_le_mul_of_nonpos_left (βhalf D) h]
  rw [pmin,max_eq_left h]
  linarith only [half_radial D]

lemma price (D : B.Radial) :
    B.S (-B.z)*(1+width ℓ (B.z^2))≤B.S B.z*(1-width ℓ (B.z^2)) := by
  have hA := stress D
  have h₁ : 0≤1-3/2*(ℓ-pmin ℓ) := by linarith only [show ℓ≤pmin ℓ from le_max_left _ _]
  have hn := npos B.run.lt B.run.right
  have ho := B.run.lower (origin_pos (Or.inl D)).le
  have hh := left_id B
  rw [origin,B.second,D.v] at hh
  rw [B.second,D.v] at ho
  have hx : width ℓ (B.z^2)≤1 := by
    have h : 0<β-ℓ := by linarith only [B.high,half_radial D]
    apply le_of_mul_le_mul_right _ h
    unfold width Tile.bias
    linarith only [hA,mul_nonneg h₁ (mul_nonneg hn.le D.pos.le),
      congrArg (fun x => (1-3/2*(ℓ-pmin ℓ))*x) hh]
  apply le_of_mul_le_mul_left _ hn
  have h₂ : width ℓ (B.z^2)*n ℓ B.z*B.S (-B.z) ≤ (1-width ℓ (B.z^2))*B.z^2*(β-ℓ) := by
    unfold width Tile.bias
    linarith only [congrArg (fun x => B.z^2*(1-3/2*(ℓ-pmin ℓ))*x) hh,
      mul_le_mul_of_nonneg_left hA (sq_nonneg B.z)]
  linarith only [h₂,mul_le_mul_of_nonneg_left ho (sub_nonneg.mpr hx)]

namespace Scope
variable (H : Scope B c)
include H

lemma radius :
    B.S (-B.z)*(1+width ℓ (B.z^2))≤B.S B.z*(1-width ℓ (B.z^2)) := by
  rcases H.kind with D|D
  · exact price D
  rw [D.zero,zero_mul]
  exact mul_nonneg B.s_pos.le (sub_nonneg.mpr H.xu)
end Scope

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
