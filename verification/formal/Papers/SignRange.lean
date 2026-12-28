import Papers.SignCubes
/-! Pull the certificate back to q, y, ℓ. Both signs of y include the origin. -/
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Polys
open BoxProof Plot
variable {q t u y m β z ℓ p k b r w e a j v x d h : ℝ}

structure Zone (q y ℓ : ℝ) : Prop where
  hq : 0≤q
  hu : q<1
  hy : y∈Icc (-1:ℝ) 1
  hl : 3/4≤ℓ
  ht : ℓ≤1
  corner : 4*(1-ℓ)*q≤7*(1-q)

def Side (y b : ℝ) := (y≤0 ∧ b=5) ∨ (0≤y ∧ b=3)

namespace Zone
variable (D : Zone q y ℓ)
include D
lemma covered (hb : Side y b) :
    ∃ u, 0<u ∧ Signs q y (u*ℓ) u (max (7*q) (15*q-7)) b := by
  rcases D with ⟨hq,hu,⟨hy,hz⟩,hl,ht,hc⟩
  rcases le_total q (7/8) with h|h
  · have hx : 8*q/7∈Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    have hd : 4*(1-ℓ)∈Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    refine ⟨1,zero_lt_one,?_⟩
    rw [max_eq_left (by linarith : 15*q-7≤7*q),one_mul]
    have he : 7/8*(8*q/7)=q := by ring
    have hf : 1-1/4*(4*(1-ℓ))=ℓ := by ring
    rcases hb with ⟨hy',rfl⟩|⟨hy',rfl⟩
    · simpa only [he,hf,neg_neg] using boxAn hx hd (r:=-y) ⟨by linarith,by linarith⟩
    simpa only [he,hf] using boxAp hx hd ⟨hy',hz⟩
  have hp : 0<1-q := by linarith
  have hx : 8*q-7∈Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  let d := 4*(1-ℓ)*q/(7*(1-q))
  have hd : d∈Icc (0:ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hq) (by positivity),
      (div_le_one (by positivity)).mpr hc⟩
  refine ⟨4*q,by linarith,?_⟩
  rw [max_eq_right (by linarith : 7*q≤15*q-7)]
  have he : 7/8+1/8*(8*q-7)=q := by ring
  have hf : 4*q-7*d*(1-q)=4*q*ℓ := by unfold d;field_simp;ring
  rcases hb with ⟨hy',rfl⟩|⟨hy',rfl⟩
  · simpa only [he,hf,neg_neg] using boxBn hx hd (r:=-y) ⟨by linarith,by linarith⟩
  simpa only [he,hf] using boxBp hx hd ⟨hy',hz⟩

lemma wpos : 0<W q y := by
  have h := mul_le_mul_of_nonneg_left (show y*y≤1 by nlinarith [D.hy.1,D.hy.2]) D.hq
  unfold W
  linarith [D.hu]

lemma kpos : 0<K q y := by
  have h := mul_le_mul_of_nonneg_left (show -9≤y*(8-y) by nlinarith [D.hy.1,D.hy.2]) D.hq
  unfold K
  linarith [D.hu]

lemma npos : 0<1-ℓ*q*y*y := by
  have w := D.wpos
  unfold W at w
  linarith [mul_nonneg (sub_nonneg.mpr D.ht) (mul_nonneg D.hq (sq_nonneg y))]

lemma lpos : 0<1+ℓ*q*y := by
  have he : 0≤ℓ := by linarith [D.hl]
  have h := mul_le_mul_of_nonneg_left D.hy.1 (mul_nonneg he D.hq)
  nlinarith [mul_le_of_le_one_left D.hq D.ht,D.hu]
end Zone
end PL01.Family.PG.Polys
