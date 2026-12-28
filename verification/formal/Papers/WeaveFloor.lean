import Papers.WeaveInitial
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

lemma nq (D : B.Radial) : n ℓ B.z*B.S (-B.z)≤w B.z*((1-ℓ)/2) := by
  have h := left_id B
  rw [origin,B.second,D.v] at h
  rw [w]
  linarith only [h,mul_le_mul_of_nonneg_left (half_radial D)
    (show 0≤1+B.z^2 by positivity)]

lemma initial_nonpos (D : B.Radial ∨ B.Straight) (hl : ℓ≤0) :
    (1-ℓ)/2≤lever B*B.F (-B.z) := by
  have h₁ : lever B*origin B=β-ℓ := by
    rw [origin,B.second,mul_left_comm,lv,mul_one]
  rw [origin,P] at h₁
  linarith only [half D,h₁,mul_nonneg (lever_pos B).le
    (mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hl (neg_nonpos.mpr B.run.hz.le))
    (B.run.nn _ B.first_mem).1)]

lemma initial_nonneg (D : B.Radial ∨ B.Straight) (hl : 0≤ℓ) :
    (1-ℓ)^2/2≤ n ℓ B.z*(lever B*B.F (-B.z)) := by
  have hn := npos B.run.lt B.run.right
  have h₁ : lever B*origin B=β-ℓ := by
    rw [origin,B.second,mul_left_comm,lv,mul_one]
  rw [origin,P] at h₁
  have hh := mul_le_mul_of_nonneg_right (half D) hn.le
  rcases D with D|D
  · have hv := lv B
    rw [D.v] at hv
    have e : lever B*B.F (-B.z)+ℓ*B.S (-B.z)=β-ℓ := by
      linarith only [h₁,congrArg (fun x => x*ℓ*B.S (-B.z)) hv]
    have h₂ := mul_le_mul_of_nonneg_left (nq D) hl
    unfold n w at *
    linarith only [h₂,hh,congrArg (fun x => x*(1-ℓ*B.z^2)) e]
  rw [D.zero,mul_zero,sub_zero] at h₁
  rw [h₁]
  have hw := mul_nonneg (mul_nonneg (sub_pos.mpr B.run.lt).le hl) (wpos B.run.right).le
  rw [w] at hw
  rw [n] at hh ⊢
  linarith only [hw,hh]

namespace Scope
variable (H : Scope B c)
include H

lemma flo : 0<floorQ ℓ := by
  unfold floorQ floorV
  have h := sub_pos.mpr (show pmin ℓ<1 by unfold pmin;exact max_lt (by linarith only [H.low]) zero_lt_one)
  have e := sub_pos.mpr B.run.lt
  positivity

lemma field (ht : t∈B.arcSet) : floorQ ℓ≤lever B*B.F t := by
  have hi := B.run.inside_arc ht
  have hv := vp B.run.lt hi
  have hk := lever_pos B
  have h := (B.run.high B.first_mem ht ht.1).2.1
  rw [v_even] at h
  have hb := mul_le_mul_of_nonneg_left h hk.le
  rcases le_total ℓ 0 with hl|hl
  · have hu : V ℓ t≤V ℓ B.z := by
      apply sqrt_le_sqrt
      unfold n
      linarith only [mul_le_mul_of_nonpos_left (show t^2≤B.z^2 by nlinarith only [ht.1,ht.2]) hl]
    apply le_of_mul_le_mul_left _ hv
    have h₀ := initial_nonpos H.kind hl
    rw [floorQ,floorV,pmin,max_eq_right hl]
    linarith only [hb,mul_le_mul_of_nonneg_left h₀ hv.le,
      mul_le_mul_of_nonneg_right hu (mul_pos hk B.fp).le]
  have hv' : V ℓ B.z≤1 := by
    nlinarith only [show V ℓ B.z^2=1-ℓ*B.z^2 from vs B.run.lt B.run.right,
      mul_nonneg hl (sq_nonneg B.z)]
  have hn : n ℓ B.z≤V ℓ B.z := by
    rw [n,← vs B.run.lt B.run.right,sq]
    exact mul_le_of_le_one_left (vp B.run.lt B.run.right).le hv'
  have ht' : V ℓ t≤1 := by
    nlinarith only [show V ℓ t^2=1-ℓ*t^2 from vs B.run.lt hi,mul_nonneg hl (sq_nonneg t)]
  rw [floorQ,floorV,pmin,max_eq_left hl]
  linarith only [initial_nonneg H.kind hl,hb,mul_le_mul_of_nonneg_right hn (mul_pos hk B.fp).le,
    mul_le_mul_of_nonneg_right ht' (mul_pos hk (B.f_pos ht)).le]
end Scope

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
