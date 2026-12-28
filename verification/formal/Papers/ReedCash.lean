import Papers.ReedRadius
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}
variable {B : Seed p ℓ β L}
open Weave

variable (D : B.Radial)
include D

lemma radial_bottom : bottom (B.z^2) ℓ (initial B)=
    (1+B.z^2)*n ℓ B.z*cash (B.z^2) ℓ (radiusLow B) (B.S (-B.z)) (originRate B+ℓ*radiusLow B) := by
  rw [bottom,term,radial_rn D,←radial_balance D]
  unfold cash initial n
  ring

lemma radial_top : top (B.z^2) ℓ (initial B)=
    bottom (B.z^2) ℓ (initial B)-2*(1+B.z^2)*n ℓ B.z*(1-radiusLow B)*initial B := by
  rw [top,bottom,radial_rn D]
  unfold initial n
  ring

lemma bottom_pos : 0<bottom (B.z^2) ℓ (initial B) := by
  rw [radial_bottom D]
  exact mul_pos (mul_pos (by positivity) (npos B.run.lt B.run.right)) (cash_pos D)

lemma cash_le :
    cash (B.z^2) ℓ (radiusLow B) (B.S (-B.z)) (originRate B+ℓ*radiusLow B)≤
    cash (B.z^2) ℓ (B.S B.z) (B.S (-B.z)) (B.F B.z/B.z) := by
  have h₁ : originRate B+ℓ*B.S B.z≤B.F B.z/B.z := by
    have h := B.run.end_P B.last_mem
    rw [originRate,le_div_iff₀ B.run.hz,add_mul,div_mul_cancel₀ _ B.run.hz.ne']
    change origin B≤B.F B.z-ℓ*B.z*B.S B.z at h
    linarith only [h]
  have h₂ : 0≤2*(1-ℓ*B.z^2)+ℓ*((1+B.z^2)*(1-B.z^2)) := by
    have hq : 0≤1-B.z^2 := sub_nonneg.mpr (Weave.zp B).le
    rcases le_total ℓ 0 with h|h
    · linarith only [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg B.z),
        mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (B.z^2)),B.run.hl]
    have hn : 0<1-ℓ*B.z^2 := npos B.run.lt B.run.right
    positivity
  have hw := sub_pos.mpr (Weave.zp B)
  unfold cash
  linear_combination (1+B.z^2)*(1-B.z^2)*h₁+
    (2*(1-ℓ*B.z^2)+ℓ*((1+B.z^2)*(1-B.z^2)))*radius_le D

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
