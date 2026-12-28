import Papers.PriceRic
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Cutoff
variable {u v d e g h j a b : ℝ}

lemma radius {q d L : ℝ} (hl : 0≤ℓ) (h1 : ℓ<1) (hq : 0≤q) (ht : q<1)
    (hd : 0<d) (ha : 0<α)
    (hΔ : (1+q)*d+(1+ℓ)*α=1-ℓ)
    (hp : d+ℓ*α≤L*d-ℓ*ρ)
    (hs : ρ+L*α=1)
    (hr : 2*q*(d+ℓ*α)≤(1-ℓ*q)*(ρ-α)) :
    α*(1+q)≤ρ*(1-q) := by
  have hn := sub_pos.mpr (show ℓ*q<1 by nlinarith only [h1,hq,ht])
  have hp' : (ρ+α)*(d+ℓ*α)≤d := by
    linear_combination α*hp+d*hs
  have hr' : 2*(α+q*d)≤(1-ℓ*q)*(ρ+α) := by
    linear_combination hr
  have e : 2*(α+q*d)*(d+ℓ*α)≤(1-ℓ*q)*d :=
    calc
      _ ≤ (1-ℓ*q)*(ρ+α)*(d+ℓ*α) :=
        mul_le_mul_of_nonneg_right hr' (add_pos_of_pos_of_nonneg hd (mul_nonneg hl ha.le)).le
      _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hp' hn.le
  have he : (1-ℓ)*α≤(1-q)*d := by
    apply le_of_mul_le_mul_right _ (show 0<2*ℓ*α+(1+ℓ*q)*d by positivity)
    have := sub_pos.mpr h1
    linear_combination (1-ℓ)*e-(1-ℓ*q)*d*hΔ
  apply le_of_mul_le_mul_left _ hn
  have hw := sub_pos.mpr ht
  linear_combination (1-q)*hr+2*q*he
end Cutoff
end PL01.Family.PG.Transfer
