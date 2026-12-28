import Papers.LichenRise
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ h x y u v s t a b c K J : ℝ}

namespace Pair
variable (r : Pair δ h)
lemma along (hy : y ∈ Icc (0:ℝ) h) (hu : u ∈ Icc (0:ℝ) y) :
    0.8*δ*(h^2-y^2)/2-0.8*δ*u*(h-y) ≤ r.z u*r.right y-r.w u*r.left y := by
  let f := fun v => r.z u*r.W v-r.w u*r.Z v
  have hv := delta_ge (f:=f) (a:=0.8*δ) (b:= -(0.8*δ*u)) hy.2 (by
    intro v hv
    have hs := r.slope u ⟨hu.1,hu.2.trans hy.2⟩ v ⟨hy.1.trans hv.1,hv.2⟩
      (hu.2.trans hv.1)
    exact ⟨_,((r.dw v).const_mul _).sub ((r.dz v).const_mul _),by linarith only [hs]⟩)
  unfold f at hv
  unfold left right
  linarith only [hv]

theorem bound (hx : x ∈ Icc (0:ℝ) y) (hy : y ≤ h) :
    0.4*δ*(y-x)*(h-y)*(h-x) ≤ r.det x y := by
  let f := fun u => r.Z u*r.right y-r.W u*r.left y
  have hv := delta_ge (f:=f) (a:= -(0.8*δ*(h-y))) (b:=0.8*δ*(h^2-y^2)/2) hx.2 (by
    intro u hu
    have hs := r.along ⟨hx.1.trans hx.2,hy⟩ ⟨hx.1.trans hu.1,hu.2⟩
    exact ⟨_,((r.dz u).mul_const _).sub ((r.dw u).mul_const _),by linarith only [hs]⟩)
  unfold f right left at hv
  unfold det right left
  linarith only [hv]

lemma ratio (hd : 0 < δ) (hh : 0 < h)
    (hx : x ∈ Icc (0:ℝ) (h/4)) (hy : y ∈ Icc (h/2) (3*h/4)) :
    0 < r.det x y ∧ (r.left x+r.left y)*(δ*h^2) ≤ 54*r.det x y := by
  have h₁ : h/4 ≤ y-x := by linarith only [hx.2,hy.1]
  have h₂ : h/4 ≤ h-y := by linarith only [hy.2]
  have h₃ : 3*h/4 ≤ h-x := by linarith only [hx.2]
  have h₄ : x < y := by linarith only [hh,h₁]
  have h₅ : y < h := by linarith only [hh,h₂]
  have h₆ : x < h := h₄.trans h₅
  have hb := r.bound ⟨hx.1,h₄.le⟩ h₅.le
  have a := sub_pos.mpr h₄
  have b := sub_pos.mpr h₅
  have c := sub_pos.mpr h₆
  refine ⟨lt_of_lt_of_le (by positivity) hb,?_⟩
  have hp := (r.size_left ⟨hx.1,h₆.le⟩).2
  have hq := (r.size_left ⟨hx.1.trans h₄.le,h₅.le⟩).2
  have he : (r.left x+r.left y)*h ≤ (16/3:ℝ)*(h-y)*(h-x) := by
    linarith only [mul_le_mul_of_nonneg_right (add_le_add hp hq) hh.le,
      mul_le_mul_of_nonneg_right h₂ c.le,mul_le_mul_of_nonneg_right h₃ b.le]
  have hw := mul_le_mul_of_nonneg_right h₁ (mul_nonneg b.le c.le)
  linarith only [hb,mul_le_mul_of_nonneg_left he (mul_pos hd hh).le,
    mul_le_mul_of_nonneg_left hw hd.le,
    mul_pos (mul_pos (mul_pos hd hh) b) c]
end Pair

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
