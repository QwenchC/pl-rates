import Papers.WeaveSetup
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Mirror.Weave
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Tile

def reduced (y a m : ℝ) := 1-(1-m*y)/a
def boosted (q y a : ℝ) := 1-q*(1-y^2)/(a*(1+q*y))
structure Row (q ℓ y a : ℝ) (f : ℝ → ℝ) : Prop where
  aff : ∀ m, (1-q)*f m=(1-m)*f q+(m-q)*f 1
  a0 : 0≤f q
  a1 : 0≤Tile.short q ℓ y a (f q)
  b0 : 0≤f 1
  b1 : 0≤Tile.long q ℓ y a (f 1)

lemma sunRow (D : Sun q ℓ u y) : Row q ℓ y (front q y) (bright q ℓ u y (front q y)) := by
  refine ⟨?_,D.HA0,D.EA0,D.HB0,D.EB0⟩
  intro m
  generalize front q y=a
  unfold bright Tile.part
  ring

lemma shadeRowA (D : Shade q ℓ u y h) :
    Row q ℓ y (rear q y h) (darkA q ℓ u y (rear q y h) (Tile.speed q y h)) := by
  refine ⟨?_,D.HA0,D.EA0,D.HB0,D.EB0⟩
  intro m
  generalize rear q y h=a
  unfold darkA dark Tile.part
  ring

lemma shadeRowB (D : Shade q ℓ u y h) :
    Row q ℓ y (rear q y h) (darkB q ℓ u y (rear q y h) (Tile.speed q y h)) := by
  refine ⟨?_,D.HA1,D.EA1,D.HB1,D.EB1⟩
  intro m
  generalize rear q y h=a
  unfold darkB dark Tile.part
  ring

lemma head (hq : 0≤q) (hu : q<1) (hy : y∈Icc (-1:ℝ) 1) : 0<1+q*y := by
  linarith only [mul_le_mul_of_nonneg_left hy.1 hq,hu]

lemma improve (hq : 0≤q) (hu : q<1) (hy : y∈Icc (-1:ℝ) 1) (ha : 0<a) :
    reduced y a 1≤boosted q y a := by
  have he := head hq hu hy
  unfold reduced boosted
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (mul_pos ha he) ha]
  linarith only [mul_nonneg ha.le (mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr hy.2))]

namespace Row
variable (D : Row q ℓ y a f)
include D
lemma nn (hu : q<1) (hi : q≤ m) (hj : m≤1) : 0≤f m := by
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hu)
  rw [D.aff]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hj) D.a0)
    (mul_nonneg (sub_nonneg.mpr hi) D.b0)

lemma boosted_lb (hq : 0≤q) (hu : q<1) (hy : y∈Icc (-1:ℝ) 1) (ha : 0<a) :
    major q ℓ y*(1-q*y^2)*a^2*boosted q y a≤2*(1-q)*f 1 := by
  have he := head hq hu hy
  have hb := D.b1
  unfold Tile.long at hb
  unfold boosted
  field_simp
  linarith only [hb]

lemma reduced_lb (hq : 0≤q) (hu : q<1) (hy : y∈Icc (-1:ℝ) 1) (ha : 0<a)
    (hm : 0≤ major q ℓ y*(1-q*y^2)) (hi : q≤ m) (hj : m≤1) :
    major q ℓ y*(1-q*y^2)*a^2*reduced y a m≤2*(1-q)*f m := by
  have hr := (mul_le_mul_of_nonneg_left (improve hq hu hy ha)
    (mul_nonneg hm (sq_nonneg a))).trans (D.boosted_lb hq hu hy ha)
  have hl : major q ℓ y*(1-q*y^2)*a^2*reduced y a q≤2*(1-q)*f q := by
    have h := D.a1
    unfold Tile.short at h
    unfold reduced
    field_simp
    linarith only [h]
  have e : (1-q)*reduced y a m=(1-m)*reduced y a q+(m-q)*reduced y a 1 := by
    unfold reduced
    ring
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
  have ha' := sub_nonneg.mpr hj
  have hb' := sub_nonneg.mpr hi
  linear_combination (1-m)*hl+(m-q)*hr+major q ℓ y*(1-q*y^2)*a^2*e-2*(1-q)*D.aff m
end Row

end PL01.Family.PG.Transfer.Seed.Mirror.Weave
