import Papers.ReedGate
import Papers.ReedPSD
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}

lemma product_bound (ha : 0<a) (hj : 0<j) (hk : 0<k) (hs : s<c) (hy : 0≤x)
    (hu : u≤c*v) (hv : 0<v) (hg : k*s≤g) (hi : 0≤ i) (hl : 0≤b)
    (he : j=1+x*s) :
    i/(a*(c-s))*(b*(k*u-g*v))≤b/(a*j)*(i*(k+x*g)*v) := by
  have hc := sub_pos.mpr hs
  have h₁ : k*u-g*v≤k*(c-s)*v := by linear_combination k*hu+v*hg
  have h₂ : k*j≤k+x*g := by rw [he];linear_combination x*hg
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ (mul_pos ha hc) (mul_pos ha hj)]
  linear_combination i*b*a*j*h₁+i*b*a*(c-s)*v*h₂

variable {B : Seed p ℓ β L}
open Weave

namespace View
variable (H : View B c T t x a b)
include H

lemma cross_bound (D : B.Radial) (hc : c=gate B) :
    B.back T c t*inlet (B.z^2) ℓ x a b (initial B)≤
      B.j T t*outlet (B.z^2) ℓ x a b (initial B) := by
  have hx := H.toScene.unit.1
  have ha := H.den
  have hb := H.num
  have he := H.toScene.upper
  rw [rz D,mul_right_comm _ (B.S t)] at he
  have hd := H.toScene.drive
  rw [rz D,one_mul] at hd
  have hf := gate_floor D
  rw [←hc] at hf
  apply le_of_mul_le_mul_left _ B.run.hz
  rw [←mul_assoc,H.line,←mul_assoc B.z,H.tilt,rz D,gain,one_mul,one_mul,inlet,outlet,cost]
  exact product_bound ha hd (mul_pos (by positivity) H.toScene.np) H.apt.sl hx hf
    (bottom_pos D) he (by positivity) (by positivity) rfl

lemma outpos (D : B.Radial) (hx : 0<x) :
    0<outlet (B.z^2) ℓ x a b (initial B) := by
  have hg : 0≤core (B.z^2) ℓ x 1 (initial B) := by
    have h := H.toScene.upper
    rw [rz D] at h
    exact le_trans (mul_nonneg (mul_nonneg (by positivity) H.toScene.ss) H.toScene.np.le) h
  have hd := bottom_pos D
  have ha := H.den
  have hb := H.num
  have hn := H.toScene.np
  have hz := B.run.hz
  unfold outlet
  positivity
end View

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
