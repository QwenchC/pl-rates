import Papers.ReedCorridor
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}
variable {B : Seed p ℓ β L}
open Weave

namespace Scene
variable (H : Scene B c t x)
include H

lemma straight_displacement (D : B.Straight) :
    2*(1-ℓ*B.z^2*x^2)*B.S t≤(1-x)*(1-ℓ*B.z^2)*B.S B.z := by
  have e := before H.neg
  rw [←B.second,←left_id B,D.zero,mul_zero,zero_add] at e
  have he : n ℓ t*B.S t≤B.z*(1-x)*origin B := by
    unfold origin at e ⊢
    linear_combination e+P ℓ B.S B.F (-B.z)*H.eq
  have h := B.run.lower (origin_pos H.scope.kind).le
  rw [D.zero,sub_zero] at h
  have hx := sub_nonneg.mpr H.unit.2
  rw [← H.nval]
  change _ ≤ (1-x)*n ℓ B.z*B.S B.z
  unfold origin at *
  linear_combination 2*he+(1-x)*h

lemma straight_guide (D : B.Straight) (hh : 0<h) (hs : 0≤guard (B.z^2) ℓ x h) :
    B.S t*((1+h*B.z^2)+B.z^2*x*(1+h*B.z^2*x))≤c*(1+h*B.z^2)-B.z*B.v*(1+h*B.z^2*x) := by
  have hx := H.unit.1
  have hi : 0≤1+h*B.z^2*x := by positivity
  have hj : 1+h*B.z^2*x≤1+h*B.z^2 := by
    exact add_le_add_right (mul_le_of_le_one_right (by positivity) H.unit.2) _
  apply le_trans _ (first_cost H.scope hi hj)
  have h₁ : 0≤1+h*B.z^2+B.z^2*x*(1+h*B.z^2*x) := by positivity
  have h₂ := B.s_pos
  apply le_of_mul_le_mul_left _ (mul_pos (show (0:ℝ)<2 by norm_num) H.np)
  unfold guard at hs
  linear_combination (1+h*B.z^2+B.z^2*x*(1+h*B.z^2*x))*H.straight_displacement D + B.S B.z*hs

lemma straight_angle (D : B.Straight) (hh : 0<h) (hs : 0≤guard (B.z^2) ℓ x h)
    (hr : B.Room T c t) (hv : T t=B.z*(1-x)/flat (B.z^2) x h) :
    B.back T c t≤B.j T t := by
  have ha := flat_pos (sq_nonneg _) (Weave.zp B) hh.le H.unit
  have hw := H.wp
  have e : T t-t=B.z*(1-B.z^2*x^2)*(1+h*B.z^2*x)/flat (B.z^2) x h := by
    rw [hv,H.eq]
    field_simp
    unfold flat
    ring
  have e' : 1-t*T t=(1-B.z^2*x^2)*(1+h*B.z^2)/flat (B.z^2) x h := by
    rw [hv,H.eq]
    field_simp
    unfold flat
    ring
  rw [Seed.back,j,div_le_div_iff₀ (sub_pos.mpr hr.sl) (sub_pos.mpr hr.angle),e,e',
    div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff_of_pos_right ha]
  have eq : B.v-t*B.S t=B.v+B.z*x*B.S t := by rw [H.eq];ring
  rw [eq]
  linear_combination (1-B.z^2*x^2)*H.straight_guide D hh hs
end Scene

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
