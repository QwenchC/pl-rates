import Papers.ModeLinePay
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

omit D in
lemma kpos : 0<B.initial := mul_pos B.lp B.s_pos

omit D in
lemma Kx : (B.flow B.initial).K B.z*B.F B.z=L*B.F (-B.z) := by
  apply mul_left_cancel₀ B.s_pos.ne'
  have h := B.flux_final B.initial
  rw [← B.ks] at h
  unfold initial at *
  linear_combination h
omit D in
lemma lowerK : (B.flow B.initial).K B.z≤L := by
  apply le_of_mul_le_mul_right _ (B.f_pos B.last_mem)
  rw [Kx]
  exact mul_le_mul_of_nonneg_left B.f_final B.lp.le

lemma price_K : (B.flow B.initial).K B.z*(B.F B.z/B.h)=B.finalRate := by
  apply mul_right_cancel₀ D.hp.ne'
  rw [mul_assoc,div_mul_cancel₀ _ D.hp.ne',D.price,Kx]
lemma end1 : B.finalRate*(1-B.S B.z)=L*(1-β) := by
  rw [show 1-B.S B.z=B.z*B.h by linarith only [D.stopX],← D.first]
  linear_combination B.z*D.price
lemma end2 : B.finalRate*(1-(B.flow B.initial).t B.z)=L*(β-ℓ) := by
  have e : 1-(B.flow B.initial).t B.z=B.h/B.v := by
    simp only [flow]
    have := B.vp'
    field_simp
    linarith only [D.stopY]
  rw [e,← mul_div_assoc,D.price,D.next,← mul_assoc,mul_div_cancel_right₀ _ B.vp'.ne']
lemma endX : (B.flow B.initial).X B.z=L*(1-β) := by
  change (B.flow B.initial).K B.z*(B.z*B.F B.z)=_
  rw [← D.first]
  linear_combination B.z*(Kx (B:=B))
lemma endY : (B.flow B.initial).Y B.z=L*(β-ℓ) := by
  change (B.flow B.initial).K B.z*(B.F B.z/B.v)=_
  rw [← mul_div_assoc,Kx,D.next,← mul_assoc,mul_div_cancel_right₀ _ B.vp'.ne']
omit D in
lemma bal : L^2*B.F (-B.z)-p*B.penalty*B.F (-B.z)=L*B.F B.z := by
  rw [penalty,mul_assoc,div_mul_cancel₀ _ B.fp.ne']
  linear_combination -L*B.stopW
end Straight
end Seed
end PL01.Family.PG.Transfer
