import Papers.LaurelResidual
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {δ h x y u v s t a b c K J : ℝ}

lemma delta_ge {f : ℝ → ℝ} (hxy : x ≤ y)
    (hf : ∀ t ∈ Icc x y, ∃ r, HasDerivAt f r t ∧ a*t+b ≤ r) :
    a*(y^2-x^2)/2+b*(y-x) ≤ f y-f x := by
  let g := fun t : ℝ => f t-(a*t^2/2+b*t)
  have hg : MonotoneOn g (Icc x y) := by
    apply rising
    intro t ht
    obtain ⟨r,hr,he⟩ := hf t ht
    refine ⟨_,hr.sub (((((hasDerivAt_id' t).pow 2).const_mul a).div_const 2).add
      ((hasDerivAt_id' t).const_mul b)),?_⟩
    norm_num
    linarith only [he]
  have hh := hg (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy
  unfold g at hh
  linarith only [hh]

lemma delta_le {f : ℝ → ℝ} (hxy : x ≤ y)
    (hf : ∀ t ∈ Icc x y, ∃ r, HasDerivAt f r t ∧ r ≤ a) :
    f y-f x ≤ a*(y-x) := by
  have h := delta_ge (a:=0) (b:= -a) (f:=fun t => -f t) hxy (by
    intro t ht
    obtain ⟨r,hr,he⟩ := hf t ht
    exact ⟨_,hr.neg,by linarith only [he]⟩)
  linarith only [h]

structure Pair (δ h : ℝ) where
  Z : ℝ → ℝ
  W : ℝ → ℝ
  z : ℝ → ℝ
  w : ℝ → ℝ
  dz : ∀ u, HasDerivAt Z (z u) u
  dw : ∀ u, HasDerivAt W (w u) u
  size : ∀ u ∈ Icc (0:ℝ) h, z u ∈ Icc (0:ℝ) 1
  slope : ∀ u ∈ Icc (0:ℝ) h, ∀ v ∈ Icc (0:ℝ) h, u ≤ v →
    0.8*δ*(v-u) ≤ z u*w v-w u*z v

namespace Pair
variable (r : Pair δ h)
def left (x : ℝ) := r.Z h-r.Z x
def right (x : ℝ) := r.W h-r.W x
def det (x y : ℝ) := r.left x*r.right y-r.left y*r.right x

lemma size_left (hx : x ∈ Icc (0:ℝ) h) : r.left x ∈ Icc (0:ℝ) (h-x) := by
  have hz := Icc_subset_Icc_left (b:=h) hx.1
  have hf : MonotoneOn r.Z (Icc (0:ℝ) h) :=
    rising fun t ht => ⟨_,r.dz t,(r.size _ ht).1⟩
  exact ⟨sub_nonneg.mpr (hf hx (right_mem_Icc.mpr (hx.1.trans hx.2)) hx.2),
    (delta_le (a:=1) hx.2 fun t ht => ⟨_,r.dz t,(r.size _ (hz ht)).2⟩).trans_eq
      (one_mul _)⟩
end Pair

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin
