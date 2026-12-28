import Papers.ReedMass
import Papers.ReedCorridor
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}
variable {B : Seed p ℓ β L}
open Weave

structure View (B : Seed p ℓ β L) (c : ℝ) (T : ℝ → ℝ) (t x a b : ℝ) : Prop
    extends Scene B c t x where
  apt : B.Room T c t
  den : 0<a
  num : 0≤b
  val : T t=B.z*b/a

namespace View
variable (H : View B c T t x a b)
include H

lemma line : B.z*B.back T c t=cost (B.z^2) x a b c (B.S t) := by
  have := H.den
  have := sub_pos.mpr H.apt.sl
  rw [Seed.back,H.val,cost]
  rw [H.eq] at *
  field_simp
  ring

lemma tilt : B.z*B.j T t=gain (B.z^2) x a b (Weave.ratio B) (B.S t) := by
  have hv := B.vp'
  have ha := H.den
  have h := H.toScene.drive
  have h₁ := sub_pos.mpr H.apt.angle
  have hh : B.v*(1+Weave.ratio B*x*B.S t)=B.v-t*B.S t := by
    rw [H.eq,Weave.ratio,lever]
    field_simp
    ring
  rw [Seed.j,H.val,gain,←hh]
  rw [H.eq] at *
  generalize (1+Weave.ratio B*x*B.S (-(B.z*x)))=e at *
  field_simp
  rw [Weave.ratio,lever]
  field_simp
  ring

lemma light :
    B.z*mass (B.z^2) ℓ x a b (originRate B) (B.S t) ≤ n ℓ t*a*B.U T t := by
  have hn := npos B.run.lt (B.run.inside_arc H.toScene.mem)
  have ha := H.den
  have hu : n ℓ t*a*B.U T t=a*w t*B.F t+n ℓ t*B.S t*B.z*b := by
    rw [U,H.val,rv,rwgt]
    field_simp
  have hw := H.toScene.wp
  rw [hu,H.toScene.nval,H.toScene.wval,mass]
  linear_combination a*(1-B.z^2*x^2)*H.toScene.state

lemma cost_bound :
    cost (B.z^2) x a b 1 (B.S t)+gain (B.z^2) x a b (Weave.ratio B) (B.S t)≤
      B.z*(B.back T c t+B.j T t) := by
  rw [mul_add,H.line,H.tilt]
  exact add_le_add_left (cost_le H.den H.apt.sl H.scope.hu (sq_nonneg _) H.toScene.unit.1 H.num) _

lemma pair_bound :
    pair (B.z^2) x a b (Weave.ratio B) (B.S t)≤
      a*(1-B.S t)*(1+Weave.ratio B*x*B.S t)*(B.z*(B.back T c t+B.j T t)) := by
  have hh := H.apt.sl.trans_le H.scope.hu
  rw [pair_eq H.den hh H.toScene.drive]
  exact mul_le_mul_of_nonneg_left H.cost_bound
    (mul_nonneg (mul_nonneg H.den.le (sub_nonneg.mpr hh.le)) H.toScene.drive.le)

lemma pair_nn : 0≤pair (B.z^2) x a b (Weave.ratio B) (B.S t) := by
  have hs := sub_pos.mpr (H.apt.sl.trans_le H.scope.hu)
  have ha := H.den
  have hb := H.num
  have hx := H.toScene.unit.1
  have hd := H.toScene.drive
  have hm := Weave.rp B
  rw [pair_eq ha (H.apt.sl.trans_le H.scope.hu) hd,cost,gain]
  positivity
end View

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
