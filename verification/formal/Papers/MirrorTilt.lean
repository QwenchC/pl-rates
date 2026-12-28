import Papers.MirrorGate
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma grow_radius (D : B.Radial) :
    B.S (-B.z)*(1+B.z^2)≤B.S B.z*(1-B.z^2) := by
  rcases le_total 0 ℓ with hl|hl
  · exact D.radius hl
  have hq := B.run.end_Q
  rw [Q,Q,D.endF] at hq
  have hx := B.first
  rw [Q] at hx
  have h₁ := mul_le_mul_of_nonneg_right B.hl.le (show 0≤1-β by linarith only [B.high])
  have hβ : 1-β≤β-ℓ := by
    linarith only [h₁,hq,D.stopX,hx,hl,congrArg (fun x => L*x) hx]
  have hb := B.second
  rw [D.v,mul_comm] at hb
  have h₂ := B.run.lower (show 0≤P ℓ B.S B.F (-B.z) by
    rw [hb];exact mul_nonneg B.run.hz.le (by linarith only [hβ,B.high]))
  rw [hb,n] at h₂
  have hh : B.S (-B.z)*(1-ℓ*B.z^2)=(1-β)-B.z^2*(β-ℓ) := by
    rw [P] at hb
    linear_combination hx-B.z*hb
  have hw := wpos B.run.right
  have hd : B.S (-B.z)*(1-ℓ*B.z^2)≤(1-B.z^2)*(β-ℓ) := by linarith only [hh,hβ]
  apply le_of_mul_le_mul_left _ (npos B.run.lt B.run.right)
  rw [n]
  rw [w] at hw
  linarith only [mul_le_mul_of_nonneg_left h₂ hw.le,
    mul_le_mul_of_nonneg_left hd (sq_nonneg B.z)]

end PL01.Family.PG.Transfer.Seed.Mirror
