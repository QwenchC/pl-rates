import Papers.PriceRic
/-! An analytic substitute for the eight trapezoid tests in IV §11.
The estimate uses the derivative of sqrt(1-t²) directly. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Cutoff
variable {u v d e g h j a b : ℝ}

lemma cubic (hx : x∈Icc (0:ℝ) 1) :
    (1-2/5*x)^2*(1+7/4*x^2) ≤ 1 := by
  have e : 0≤80-191*x+140*x^2-28*x^3 := by
    have h := pow_nonneg (sub_nonneg.mpr hx.2) 3
    nlinarith only [h,sq_nonneg (112*(1-x)-5)]
  have := hx.1
  linear_combination (x/100)*e

lemma lower (hu : 0≤u) :
    (2-u^2)*(1+u)<211/100*(1+3/5*u) := by
  have h := mul_nonneg (sq_nonneg (u-13/50)) (add_nonneg hu (show 0≤26/50 by norm_num))
  nlinarith only [h,sq_nonneg (u-664/2500)]

lemma increase (hd : (7:ℝ)/4≤d) (x : ℝ) :
    (7/4)^2*(1+d)*(1+d*x^2) ≤ d^2*(1+7/4)*(1+7/4*x^2) := by
  have hp : 0≤d-7/4 := sub_nonneg.mpr hd
  have hh := mul_nonneg hp (sq_nonneg x)
  have h1 := mul_nonneg hp (show 0≤d by linarith only [hd])
  have h2 := mul_nonneg h1 (sq_nonneg x)
  linarith only [hp,hh,h1,h2]

lemma bound (hd : (7:ℝ)/4≤d) (hx : x∈Icc (0:ℝ) 1)
    (he : 0<e) (hg : 0<g)
    (hd1 : e^2*(1+d)=1) (hd2 : g^2*(1+d*x^2)=1) :
    (211:ℝ)/100*(1-2/5*x)≤2*d*e*g := by
  have hp : 0<d := by linarith only [hd]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (show 0<(1+d)*(1+d*x^2) by positivity)
  have h : (2*d*e*g)^2*((1+d)*(1+d*x^2))=4*d^2 := by
    rw [show (2*d*e*g)^2*((1+d)*(1+d*x^2))=
      4*d^2*(e^2*(1+d))*(g^2*(1+d*x^2)) by ring,hd1,hd2]
    ring
  rw [h]
  have a := mul_le_mul_of_nonneg_left (increase hd x) (sq_nonneg (1-2/5*x))
  have b := mul_le_mul_of_nonneg_left (cubic hx) (sq_nonneg d)
  linarith only [a,b,sq_nonneg d]
end Cutoff
end PL01.Family.PG.Transfer
