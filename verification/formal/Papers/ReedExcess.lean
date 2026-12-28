import Papers.ReedRatio
import Papers.ReedStraight
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}

lemma carry {A : ℝ} (hu : 0<u) (he : 0<j) (hi : 0≤ i-j) (hk : 0<k)
    (hc : r*i≤ s*j) (hp : d≤u*(r+s))
    (hf : 0≤(i+j)*g+(i-j)*A) (hd : A=k*d) (hg : g<k*o) :
    u*(r-s)<o := by
  have h := le_of_sub_nonneg hi
  have hx : 0< i+j := add_pos (he.trans_le h) he
  have hm : (i+j)*(u*(r-s))≤ -(i-j)*d := by
    linear_combination 2*u*hc+(i-j)*hp
  rw [hd] at hf
  apply lt_of_mul_lt_mul_left _ (mul_pos hx hk).le
  linear_combination k*hm+hf+(i+j)*hg

variable {B : Seed p ℓ β L}
open Weave

namespace View
variable (H : View B c T t x a b)
include H

lemma rate (hT : HasDerivAt T ((b*ax-bx*a)/a^2) t) :
    energy (B.z^2) ℓ (pmin ℓ) x a ax b bx < n ℓ t*a^2*Ω p ℓ T t := by
  have hn := npos B.run.lt (B.run.inside_arc H.toScene.mem)
  have ha := H.den
  have h : n ℓ t*a^2*Ω p ℓ T t =
      w t*n ℓ t*(b*ax-bx*a)+p*w t*a^2+3*t*(1-ℓ)*B.z*b*a-n ℓ t*B.z^2*b^2 := by
    rw [Ω,hT.deriv,H.val,rwgt]
    generalize n ℓ t=d at hn ⊢
    field_simp
  have hw := H.toScene.wp
  rw [h,H.toScene.nval,H.toScene.wval,H.eq,energy]
  linear_combination (1-B.z^2*x^2)*a^2*floor_p B

lemma radial_excess (D : B.Radial) (hc : c=gate B) (hx : 0<x)
    (K : Bend (B.z^2) ℓ (pmin ℓ) x a ax b bx a₀ b₀)
    (hT : HasDerivAt T ((b*ax-bx*a)/a^2) t) :
    B.U T t*(B.back T c t-B.j T t)<Ω p ℓ T t := by
  have hu := radial_range D
  have tr := K.three hu
  rw [←rz D] at tr
  have hn := npos B.run.lt (B.run.inside_arc H.toScene.mem)
  have ha := H.den
  have hf := K.flow_sign hu
  rw [flow,tip,mul_assoc _ (1-ℓ) (a^2),mul_assoc _ (1-B.z^2*x^2)] at hf
  refine carry H.apt.hu (H.outpos D hx) (K.top_sign hu) (mul_pos hn (sq_pos_of_pos ha))
    (H.cross_bound D hc) (H.ps tr) hf ?_ (H.rate hT)
  rw [rwgt,←H.toScene.wval]
  generalize n ℓ t=d at hn ⊢
  field_simp

lemma straight_excess (D : B.Straight) (hh : 0<h) (ha : a=flat (B.z^2) x h)
    (hb : b=1-x) (K : Line (B.z^2) ℓ (pmin ℓ) x h)
    (hT : HasDerivAt T ((b*df (B.z^2) x h-(-1)*a)/a^2) t) :
    B.U T t*(B.back T c t-B.j T t)<Ω p ℓ T t := by
  subst a b
  have h₁ := H.toScene.straight_angle D hh K.disc H.apt H.val
  have h₂ := lt_of_le_of_lt K.ode (H.rate hT)
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos H.apt.hu.le (sub_nonpos.mpr h₁))
    (pos_of_mul_pos_right h₂ (mul_nonneg
      (npos B.run.lt (B.run.inside_arc H.toScene.mem)).le (sq_nonneg _)))
end View

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
