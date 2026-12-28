import Papers.ModeLineConstant
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Seed
variable {B : Seed p ℓ β L}

namespace Straight
variable (D : B.Straight)
include D

set_option maxHeartbeats 800000 in
lemma energy :
    (B.flow B.initial).K B.z+p*(B.income B.initial B.z+B.penalty)=L^2 := by
  have hi := B.e_form (-B.z) B.run.left
  have he := B.e_form B.z B.run.right
  have hj := B.pay B.initial
  rw [D.zero,neg_sq] at hi
  rw [← B.ks,B.mark_eq,B.mark_eq,D.zero] at hj
  have hk : B.initial=L*B.S B.z := rfl
  apply mul_right_cancel₀ B.run.e_pos.ne'
  linear_combination -(B.flow B.initial).K B.z*he+p*hj+(L^2-p*B.penalty)*hi+
    ((B.z^2+ratioE p ℓ)*B.F B.z-p*B.S B.z*B.z*(1+ratioE p ℓ))*(Kx (B:=B))-
    (B.z^2+ratioE p ℓ)*B.F (-B.z)*(bal (B:=B))+p*B.z*B.F (-B.z)*(1+ratioE p ℓ)*hk

omit D in
lemma line_pos : 0<B.lineFactor := div_pos B.run.hz B.vp'
omit D in
lemma penalty_pos : 0≤B.penalty := div_nonneg (mul_nonneg B.lp.le B.nn) B.fp.le
lemma gap : (B.flow B.initial).t B.z<B.S B.z := by
  change B.z*B.S B.z/B.v<B.S B.z
  rw [div_lt_iff₀' B.vp']
  exact mul_lt_mul_of_pos_right D.v B.s_pos
lemma limitS : Tendsto B.S (𝓝[>] (-B.z)) (𝓝 0) :=
  D.zero ▸ (B.cont_S B.first_mem).continuousWithinAt
lemma limitT : Tendsto (B.flow B.initial).t (𝓝[>] (-B.z)) (𝓝 0) := by
  have e := ((tendsto_id.mono_left nhdsWithin_le_nhds).mul D.limitS).div_const B.v
  rw [mul_zero,zero_div] at e
  exact e
lemma limitX : Tendsto (B.flow B.initial).x (𝓝[>] (-B.z)) (𝓝 (-(1-β))) := by
  rw [← D.first,← neg_mul]
  exact (continuousAt_id.mul (B.cont_F B.first_mem)).continuousWithinAt
lemma limitY : Tendsto (B.flow B.initial).y (𝓝[>] (-B.z)) (𝓝 (β-ℓ)) := by
  have h := (B.cont_F B.first_mem).div_const B.v
  rw [← show B.F (-B.z)/B.v=β-ℓ from (div_eq_iff B.vp'.ne').mpr D.next]
  exact h.continuousWithinAt
end Straight
end Seed
end PL01.Family.PG.Transfer
