import Papers.CutoffCompare
import Papers.SignFinal
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}

namespace Frame.Spot
variable {L : Frame p ℓ} (D : L.Spot z)
include D

theorem corner (hz : 0<z) : 4*(1-ℓ)*z^2≤7*(1-z^2) := by
  by_contra! h
  have hx : 7/4≤Cutoff.xi ℓ z := (le_div_iff₀ (wpos D.abs)).mpr (by
    unfold w
    linarith only [h])
  obtain ⟨S,F,U,hs,hf,he,_⟩ := L.arc hz D.hu le_rfl zero_le_one (by norm_num)
  have h1 := Cutoff.compare U hs hf hx
  rw [he,L.top_eq] at h1
  linarith only [h1,mul_le_mul_of_nonneg_left D.mass hz.le]

lemma zone (hz : 0<z) (hl : 3/4≤ℓ) (ht : t∈Icc (-z) z) :
    Polys.Zone (z^2) (t/z) ℓ := by
  refine ⟨sq_nonneg _,D.qlt,?_,hl,L.lt.le,D.corner hz⟩
  exact ⟨(le_div_iff₀ hz).mpr (by simpa using ht.1),
    (div_le_iff₀ hz).mpr (by simpa using ht.2)⟩

theorem signs (hz : 0<z) (hl : 3/4≤ℓ) (ht : t∈Icc (-z) z) :
    Polys.Target (z^2) (t/z) ℓ := Polys.polynomial_signs (D.zone hz hl ht)
end Frame.Spot
end PL01.Family.PG.Transfer
