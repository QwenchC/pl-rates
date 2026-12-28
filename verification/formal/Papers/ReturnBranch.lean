import Papers.CutoffReturn
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}

open Cutoff

lemma bump_le {z t : ℝ} (ht : t∈Icc (-z) z) : bump z t≤z := by
  rw [bump]
  linarith only [ht.1]

namespace Radial
variable (D : B.Radial)
include D
lemma blend_lower (hl : 0≤ℓ) (ht : 0<T B.z) :
    B.S B.z+(1-B.S B.z)*B.z^2 ≤ B.blend T := by
  have hf := B.f_pos B.last_mem
  have hp : 0<B.rv B.z :=
    mul_pos (div_pos (wpos B.run.right) (npos B.run.lt B.run.right)) hf
  have hu : 0<B.U T B.z := add_pos hp (mul_pos B.s_pos ht)
  have hz : B.S B.z*(T B.z/B.U T B.z)≤1 := by
    rw [← mul_div_assoc,div_le_iff₀ hu,one_mul,U]
    exact le_add_of_nonneg_left hp.le
  have e := D.zeta hl (div_pos ht hu).le hz
  have h := add_pos B.lp (D.positive_exit ht)
  change 2*B.exitCost T≤(1-B.z^2)*(L+B.exitCost T) at e
  have h1 := mul_nonneg (wpos B.run.right).le h.le
  have h2 : B.exitCost T≤(1-B.z^2)*(L+B.exitCost T) := by
    linarith only [h1,e,D.positive_exit ht]
  rw [blend,le_div_iff₀ h]
  have := sub_pos.mpr D.unit
  linear_combination (1-B.S B.z)*h2

lemma target {F : Frame p ℓ} (Z : F.Spot B.z) (hl : 3/4≤ℓ)
    (hT : 0<T B.z) (ht : t∈B.arcSet) :
    (B.v-t*B.S t)*bump B.z t ≤ B.blend T-B.S t := by
  have he : 0≤ℓ := by linarith only [hl]
  have h0 : 0≤P ℓ B.S B.F (-B.z) := by
    rw [P, mul_neg,neg_mul,sub_neg_eq_add]
    exact add_nonneg B.fp.le (mul_nonneg (mul_nonneg he B.run.hz.le) D.pos.le)
  have e := restore B.run Z hl h0 (D.radius he) ht
  have h := mul_le_mul_of_nonneg_left (bump_le ht)
    (mul_nonneg (sub_nonneg.mpr D.unit.le) B.run.hz.le)
  rw [D.v]
  linarith only [e,h,D.blend_lower he hT]
end Radial

namespace Straight
variable (D : B.Straight)
include D
lemma target {F : Frame p ℓ} (Z : F.Spot B.z) (hl : 3/4≤ℓ)
    (ht : t∈B.arcSet) :
    (B.v-t*B.S t)*bump B.z t ≤ 1-B.S t := by
  have h0 : 0≤P ℓ B.S B.F (-B.z) := by simpa [P,D.zero] using B.fp.le
  have hr : B.S (-B.z)*(1+B.z^2)≤B.S B.z*(1-B.z^2) := by
    rw [D.zero,zero_mul]
    exact mul_nonneg B.s_pos.le (wpos B.run.right).le
  have e := restore B.run Z hl h0 hr ht
  have h := mul_le_mul_of_nonneg_left (bump_le ht) D.hp.le
  rw [← D.stopY]
  linarith only [e,h,D.stopX]
end Straight
end Seed
end PL01.Family.PG.Transfer
