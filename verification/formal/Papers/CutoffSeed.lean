import Papers.CutoffRatio
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Seed
variable {B : Seed p ℓ β L}

namespace Radial
variable (D : B.Radial)
include D

lemma radius (hl : 0≤ℓ) :
    B.S (-B.z)*(1+B.z^2) ≤ B.S B.z*(1-B.z^2) := by
  let d := B.F (-B.z)/B.z
  have hd : 0<d := div_pos B.fp B.run.hz
  have hd' : B.F (-B.z)=B.z*d := (mul_div_cancel₀ _ B.run.hz.ne').symm
  have he : P ℓ B.S B.F (-B.z)=B.z*(d+ℓ*B.S (-B.z)) := by rw [P,hd'];ring
  have hs := B.first
  rw [Q,hd'] at hs
  have hb := B.second
  rw [D.v,he,mul_comm (β-ℓ)] at hb
  have hb' := mul_left_cancel₀ B.run.hz.ne' hb
  have hq : B.z^2<1 := by nlinarith only [B.run.hz,B.run.ht]
  apply Cutoff.radius hl B.run.lt (sq_nonneg B.z) hq hd D.pos _ _ D.stopX
  · have hr := B.run.lower (show 0≤P ℓ B.S B.F (-B.z) by
      rw [he];exact mul_nonneg B.run.hz.le (add_nonneg hd.le (mul_nonneg hl D.pos.le)))
    rw [he,n] at hr
    linarith only [hr]
  · linarith only [hb',hs]
  have hp := B.run.end_P B.last_mem
  rw [he,P,D.endF,hd'] at hp
  apply le_of_mul_le_mul_left _ B.run.hz
  linarith only [hp]

lemma zeta {q : ℝ} (hl : 0≤ℓ) (hq : 0≤q) (hh : B.S B.z*q≤1) :
    2*((1-B.S B.z)*q)≤(1-B.z^2)*(L+(1-B.S B.z)*q) := by
  have h1 := D.radius hl
  have h : B.S (-B.z)*(1+B.z^2)*q≤1-B.z^2 := by
    refine (mul_le_mul_of_nonneg_right h1 hq).trans ?_
    have he : 0≤1-B.z^2 := wpos B.run.right |>.le
    linarith only [mul_le_mul_of_nonneg_left hh he]
  rw [show 1-B.S B.z=L*B.S (-B.z) by linarith only [D.stopX]]
  have := B.lp
  linear_combination L*h
end Radial
end Seed
end PL01.Family.PG.Transfer
