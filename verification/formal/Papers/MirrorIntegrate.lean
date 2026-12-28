import Papers.MirrorAverage
import Papers.MirrorStart
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Forms

lemma average (D : B.Radial ∨ B.Straight) (ht : 0< t) (hh : t≤B.z) :
    R ℓ t*B.S (-t)+2*t*avg (gamma ℓ t) (ℓ*t^2)*origin B≤R ℓ t*B.S t := by
  let f := prim (gamma ℓ t) (ℓ*t^2)
  let a := fun y => 1-(1-gamma ℓ t)*Forms.ker (ℓ*t^2) y
  have hi (y : ℝ) (h : y∈Icc (-1:ℝ) 1) : t*y∈B.arcSet := by
    apply abs_le.mp
    rw [abs_mul,abs_of_pos ht]
    exact (mul_le_of_le_one_right ht.le (abs_le.mpr h)).trans hh
  have h : f 1*origin B*t-f (-1)*origin B*t ≤
      R ℓ (t*1)*B.S (t*1)-R ℓ (t*(-1))*B.S (t*(-1)) := by
    refine compare_derivs (f:=fun y => f y*origin B*t)
      (g:=fun y => R ℓ (t*y)*B.S (t*y)) (f':=fun y => a y*origin B*t)
      (g':=fun y => gamma ℓ (t*y)*P ℓ B.S B.F (t*y)*t)
      (by norm_num : (-1:ℝ)≤1) (fun y _ => ?_) (fun y e => ?_) ?_
    · exact ((prim_deriv _ _ _).mul_const _).mul_const _
    · have hd : HasDerivAt (fun y => t*y) t y := by
        simpa using (hasDerivAt_id' y).const_mul t
      exact (B.run.rsd (B.run.inside_arc (hi _ e))).comp y hd
    intro y hy
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (ker_bound B.run.lt ht (hh.trans_lt B.run.ht) (abs_le.mpr hy))
      (B.run.end_P (hi _ hy)) (origin_pos D).le
      (gp B.run.lt (B.run.inside_arc (hi _ hy))).le) ht.le
  rw [mul_one,mul_neg_one,R_even,← sub_mul,← sub_mul] at h
  unfold f at h
  rw [prim_ends] at h
  linarith only [h]
end PL01.Family.PG.Transfer.Seed.Mirror
