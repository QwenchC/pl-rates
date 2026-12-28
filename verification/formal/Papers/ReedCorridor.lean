import Papers.ReedScene
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}
variable {B : Seed p ℓ β L}
open Weave

namespace Scene
variable (H : Scene B c t x)
include H

lemma upper : (Weave.ratio B+B.z^2)*B.S t*(1-ℓ*B.z^2*x^2)≤
    core (B.z^2) ℓ x (Weave.ratio B) (initial B) := by
  have e := before H.neg
  rw [← B.second,←left_id B] at e
  have hi : n ℓ t*B.S t≤(t+B.z)*origin B+initial B := by
    unfold initial origin at *
    linarith only [e]
  rw [H.transfer,←H.nval,mul_assoc,mul_comm (B.S t)]
  exact mul_le_mul_of_nonneg_left hi (add_nonneg (Weave.rp B).le (sq_nonneg _))

lemma lower : core (B.z^2) ℓ x (Weave.ratio B) (initial B)*(2*(1-B.z^2))≤
    (Weave.ratio B+B.z^2)*B.S t*bl (B.z^2) ℓ x := by
  rw [H.transfer,H.div_eq,mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (Weave.rp B).le (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (gp B.run.lt B.run.right)
  have hw := sub_pos.mpr (Weave.zp B)
  have hs := H.ss
  unfold initial
  linear_combination 2*(1-B.z^2)*orbit_lower H.scope H.mem+B.S t*major_bound H.mem

lemma state :
    B.z*(originRate B-ℓ*x*B.S t)≤B.F t := by
  have he : origin B≤P ℓ B.S B.F t := B.run.end_P H.mem
  rw [P,H.eq] at he
  rw [H.eq]
  rw [mul_sub,originRate,mul_div_cancel₀ _ B.run.hz.ne']
  linarith only [he]

lemma drive : 0<1+Weave.ratio B*x*B.S t :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg (Weave.rp B).le H.unit.1) H.ss)
end Scene

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
