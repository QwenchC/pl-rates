import Papers.MirrorTilt
import Papers.MirrorBent
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}

lemma entry_bound (D : B.Radial) :
    (1+B.z^2)*(1+B.S (-B.z))≤2*gate B := by
  let Q := mark B/B.U (fun _ => mark B) B.z
  have hm := mark_pos B
  have hy := room B.last_mem D.unit
  have hu : 0<B.U (fun _ => mark B) B.z := add_pos hy.rv_pos (mul_pos B.s_pos hm)
  have hq : 0<Q := div_pos hm hu
  have hs : B.S B.z*Q≤1 := by
    rw [show Q=mark B/B.U (fun _ => mark B) B.z from rfl,← mul_div_assoc,div_le_one hu,U]
    exact le_add_of_nonneg_left hy.rv_pos.le
  have hr := grow_radius D
  have h₁ : B.S (-B.z)*(1+B.z^2)*Q≤1-B.z^2 := by
    refine (mul_le_mul_of_nonneg_right hr hq.le).trans ?_
    have he : 0≤1-B.z^2 := (wpos B.run.right).le
    linarith only [mul_le_mul_of_nonneg_left hs he]
  have h₂ : 2*((1-B.S B.z)*Q)≤(1-B.z^2)*(L+(1-B.S B.z)*Q) := by
    rw [show 1-B.S B.z=L*B.S (-B.z) by linarith only [D.stopX]]
    have := B.lp
    linear_combination L*h₁
  have hk := mul_pos (sub_pos.mpr D.unit) hq
  change (1+B.z^2)*(1+B.S (-B.z))≤2*((L+B.S B.z*((1-B.S B.z)*Q))/(L+(1-B.S B.z)*Q))
  rw [← mul_div_assoc,le_div_iff₀ (add_pos B.lp hk)]
  linarith only [mul_le_mul_of_nonneg_right hr (add_pos B.lp hk).le,
    mul_le_mul_of_nonneg_left h₂ (sub_pos.mpr D.unit).le]

lemma radial_test (D : B.Radial) : BackTest B (gate B) := by
  have he := entry_bound D
  have hq : B.S (-B.z)*(1+B.z^2)≤1-B.z^2 :=
    (grow_radius D).trans (mul_le_of_le_one_left (wpos B.run.right).le D.unit.le)
  have hw : 0≤1-B.z^2 := (wpos B.run.right).le
  apply criterion (c:=gate B) (D.small (T:=fun _ => mark B) (mark_pos B)).le <;> rw [D.v]
  · linarith only [mul_le_mul_of_nonneg_right he (show 0≤1+B.z^2 by positivity),
      mul_le_mul_of_nonneg_right hq hw]
  linarith only [he,hq]

end PL01.Family.PG.Transfer.Seed.Mirror
