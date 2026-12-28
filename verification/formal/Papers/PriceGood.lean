import Papers.PriceSufficient
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}

namespace Room
variable (H : B.Room T c t)
include H

lemma j_eq : (1-(B.flow 1).t t)*B.j T t=(1-t*T t)/B.v := by
  have := B.vp'
  have := sub_pos.mpr H.angle
  simp only [flow,j]
  field_simp
lemma strong (hc : c≤1) (hΩ : 0≤Ω p ℓ T t)
    (he : B.term T t*B.F t+B.bulk T t*B.S t≥1-ℓ) : B.good T c t := by
  let a := (B.flow 1).t t
  have ha : a≤B.S t := by
    change t*B.S t/B.v≤B.S t
    rw [div_le_iff₀' B.vp']
    exact mul_le_mul_of_nonneg_right (H.mem.2.trans B.hv) H.hs
  have h1 := H.trim (a:=a) he rfl
  rw [term] at h1
  have h2 : B.S t≤B.S t/c := (le_div_iff₀ H.cp).mpr (mul_le_of_le_one_right H.hs hc)
  have h3 : T t-t≤(T t-t)/c :=
    (le_div_iff₀ H.cp).mpr (mul_le_of_le_one_right (sub_nonneg.mpr H.high) hc)
  unfold good
  apply le_of_mul_le_mul_right _ (sub_pos.mpr H.rc)
  rw [H.sum_eq _ H.rc,H.j_eq]
  have h4 := mul_nonneg (sub_nonneg.mpr (ha.trans h2)) (mul_nonneg H.hu.le H.j_pos)
  have h5 := mul_le_mul_of_nonneg_right h2 hΩ
  have h6 := mul_le_mul_of_nonneg_left h3 H.hu.le
  unfold a at *
  linarith only [h1,h4,h5,h6]
end Room
end Seed
end PL01.Family.PG.Transfer
