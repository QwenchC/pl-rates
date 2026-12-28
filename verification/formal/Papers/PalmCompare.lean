import Papers.PalmActive
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc.Shield
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ} {Z : Set E}
variable {η : ℝ} {F : Smooth E} {P U₀ : E}
namespace Haven
variable (f : Haven E q ε ξ ω R)

variable {f : Haven E q ε ξ ω R}
namespace Active
variable (h : f.Active Y i r)
include h
lemma win (hj : j ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) q.R) :
    f.pay Y j s ≤ f.pay Y i r := by
  rw [pay,plane,combine]
  linarith only [mul_le_mul_of_nonneg_left h.left hj.1,
    mul_le_mul_of_nonneg_left (h.right s hs) (sub_nonneg.mpr hj.2)]
lemma earlier (hx : f.Active X j s) :
    f.pay Y i r ≤ f.pay X j s-⟪f.mix i r,Y-X⟫ := by
  have he := hx.win h.unit h.range
  have hb : f.pay Y i r=f.pay X i r-⟪f.mix i r,Y-X⟫ := by
    rw [pay,aff,pay,aff,inner_sub_right]
    change (f.plane i r).2-⟪f.mix i r,Y⟫ =
      (f.plane i r).2-⟪f.mix i r,X⟫-(⟪f.mix i r,Y⟫-⟪f.mix i r,X⟫)
    ring
  linarith only [he,hb]

lemma mono (hx : f.Active X j s) : ⟪f.mix i r-f.mix j s,Y-X⟫ ≤ 0 := by
  have hg := hx.earlier h
  rw [←neg_sub Y,inner_neg_right] at hg
  rw [inner_sub_left]
  linarith only [h.earlier hx,hg]
end Active

end Haven

end Arc.Shield

end Coin.Trails
end PL01.Family
