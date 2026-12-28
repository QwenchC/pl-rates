import Papers.CutoffZone
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Polys
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Zone
variable (Z : Zone q y ℓ)
include Z
lemma slope_pos (hp : ℓ≤p) (hm : m∈Icc q 1) : 0≤(1-m*y)*(p-ℓ) := by
  have h : m*y≤1 := (mul_le_of_le_one_right (Z.hq.trans hm.1) Z.hy.2).trans hm.2
  exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp)
lemma shift (p m : ℝ) : Hone q y ℓ p m=Hone q y ℓ ℓ m+(1-m*y)*(p-ℓ) := by
  have h : 0<nu q y ℓ := Z.npos
  have := Z.wpos
  simp only [Hone,Jone,Om]
  field_simp
  ring
lemma hpos (hp : ℓ≤p) (hm : m∈Icc q 1) : 0≤Hone q y ℓ p m := by
  rw [Z.shift]
  exact add_nonneg ((polynomial_signs Z).h m hm) (Z.slope_pos hp hm)

lemma base_test :
    loss q y 1≤(1-ℓ*q+ℓ*q*(1+y)*loss q y 1)/(1+ℓ*q*y) := by
  have h : loss q y 1≤1 := sub_le_self _ (div_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (by rw [one_mul];exact Z.hy.2))) Z.kpos.le)
  have e : ℓ*q<1 :=
    (mul_le_of_le_one_left Z.hq Z.ht).trans_lt Z.hu
  rw [le_div_iff₀ Z.lpos]
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr e.le)]

lemma low_shift (hm : m∈Icc q 1) : 5*nu q y ℓ*loss q y m≤3*Hone q y ℓ ℓ m := by
  let f := fun t => 3*Hone q y ℓ ℓ t-5*nu q y ℓ*loss q y t
  have D := polynomial_signs Z
  have ht : 0≤f 1 := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left Z.base_test
      (mul_nonneg (by norm_num) Z.npos.le)).trans D.h1)
  apply sub_nonneg.mp
  apply affine_sign (F:=f) Z.hu (sub_nonneg.mpr D.hq) ht hm
  unfold f Hone Jone Bbar loss
  ring

lemma test (hp : ℓ≤p) (hm : m∈Icc q 1) : 5*nu q y ℓ*loss q y m≤3*Hone q y ℓ p m := by
  rw [Z.shift]
  linarith only [Z.low_shift hm,Z.slope_pos hp hm]
lemma strong_test (hp : ℓ≤p) :
    5*nu q y ℓ*((1-ℓ*q+ℓ*q*(1+y)*loss q y 1)/(1+ℓ*q*y))≤3*Hone q y ℓ p 1 := by
  rw [Z.shift]
  linarith only [(polynomial_signs Z).h1,Z.slope_pos hp (right_mem_Icc.mpr Z.hu.le)]
end Zone
end PL01.Family.PG.Polys
