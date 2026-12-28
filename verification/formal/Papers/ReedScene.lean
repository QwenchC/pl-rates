import Papers.ReedBend
import Papers.ReedPolar
import Papers.WeaveRight
import Papers.MirrorFront
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Reed
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o ax bx a₀ b₀ n₀ w₀ r₀ t₀ x₀ y₀ : ℝ}
variable {f X Y T : ℝ → ℝ}
variable {B : Seed p ℓ β L}
open Weave

def initial (B : Seed p ℓ β L) := n ℓ B.z*B.S (-B.z)
def originRate (B : Seed p ℓ β L) := origin B/B.z

lemma balance (B : Seed p ℓ β L) :
    (Weave.ratio B+B.z^2)*originRate B=1-ℓ-initial B := by
  have hz := B.run.hz
  unfold originRate initial
  rw [←left_sum B]
  unfold Weave.ratio
  field_simp
  ring

lemma radial_range (D : B.Radial) :
    initial B∈Icc 0 (limit (B.z^2) (pmin ℓ)) := by
  refine ⟨mul_nonneg (npos B.run.lt B.run.right).le D.pos.le,?_⟩
  unfold initial limit pmin
  rcases le_total ℓ 0 with h|h
  · rw [max_eq_right h]
    have he := left_id B
    rw [origin,B.second,D.v] at he
    linarith only [he,mul_le_mul_of_nonneg_left (βhalf D) (show 0≤1+B.z^2 by positivity),
      mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg B.z)]
  rw [max_eq_left h]
  have hg := nq D
  rw [w] at hg
  linarith only [hg]

structure Scene (B : Seed p ℓ β L) (c t x : ℝ) : Prop where
  scope : Scope B c
  neg : t∈Icc (-B.z) 0
  eq : t= -(B.z*x)

namespace Scene
variable (H : Scene B c t x)
include H

lemma arg : t/B.z= -x := by
  have := B.run.hz
  rw [H.eq]
  field_simp
lemma mem : t∈B.arcSet := ⟨H.neg.1,H.neg.2.trans B.run.hz.le⟩
lemma unit : x∈Icc (0:ℝ) 1 := by
  have h₀ := div_nonpos_of_nonpos_of_nonneg H.neg.2 B.run.hz.le
  have h₁ := (Weave.yp H.mem).1
  rw [H.arg] at h₀ h₁
  exact ⟨by linarith,by linarith⟩
lemma nval : n ℓ t=1-ℓ*B.z^2*x^2 := by rw [n,H.eq];ring
lemma wval : w t=1-B.z^2*x^2 := by rw [w,H.eq];ring
lemma np : 0<1-ℓ*B.z^2*x^2 := H.nval ▸ npos B.run.lt (B.run.inside_arc H.mem)
lemma wp : 0<1-B.z^2*x^2 := H.wval ▸ wpos (B.run.inside_arc H.mem)
lemma ss : 0≤B.S t := (B.run.nn t H.mem).1
lemma div_eq : bl (B.z^2) ℓ x=Tile.major (B.z^2) ℓ (t/B.z) := by
  rw [bl,Tile.major,H.arg,neg_sq]
lemma transfer :
    core (B.z^2) ℓ x (Weave.ratio B) (initial B) =
      (Weave.ratio B+B.z^2)*((t+B.z)*origin B+initial B) := by
  have h := left_sum B
  rw [H.eq,core]
  unfold initial Weave.ratio
  linear_combination -(B.z^2*(1-x))*h

end Scene

end PL01.Family.PG.Transfer.Seed.Mirror.Reed
