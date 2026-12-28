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
namespace Haven.Site
variable {f : Haven E q ε ξ ω R} (h : f.Site Y i r)
include h

lemma near (hz : f.Small z) (hY : Y=f.atY l j r+z) (hj : j ∈ Icc (0:ℝ) 1) :
    q.base-11*ξ+q.m*j+(1-j)*r ≤ f.pay Y i r := by
  have hv := h.right 0 (left_mem_Icc.mpr f.h.R.le)
  rw [f.top_aff,f.line_zero] at hv
  have he : ⟪f.B,Y⟫= (1-j)*(q.m-q.loss r)+⟪f.B,z⟫ := by
    rw [hY]
    simp only [Frame.atY,Frame.mix,inner_add_right,real_inner_smul_right,f.axes.ba,f.dotB]
    ring
  rw [he,Data.loss] at hv
  linarith only [hv,(abs_le.mp hz.bx).2,
    mul_nonneg (sub_nonneg.mpr hj.2) (mul_nonneg f.h.ap.le (sq_nonneg r))]

lemma lower : q.base-11*ξ ≤ f.pay Y i r := by
  obtain ⟨l,j,z,hj,_,hz,hY⟩ := h.form
  linarith only [h.near hz hY hj,mul_nonneg (sub_nonneg.mpr hj.2) h.range.1,
    mul_nonneg f.h.m.le hj.1]

lemma DC (hz : f.Small z) (hY : Y=f.atY l j r+z) (hj : j ∈ Icc (0:ℝ) 1)
    (z₀ : q.Root s u y) : q.low*j+q.fc*(1-j)*r ≤ f.pay Y i r-aff (f.bill s u y) Y := by
  have he := mul_le_mul_of_nonneg_left (f.cross h.range z₀) (sub_nonneg.mpr hj.2)
  have hv := mul_le_mul_of_nonneg_right z₀.ub hj.1
  rw [f.bill_aff]
  simp only [aff,Frame.exit,f.height z₀,Data.low]
  have hg : ⟪f.grad s u y,Y⟫=(1-j)*⟪f.grad s u y,f.T r⟫+⟪f.grad s u y,z⟫ := by
    rw [hY]
    simp only [Frame.atY,Frame.mix,inner_add_right,real_inner_smul_right,f.GA]
    ring
  rw [hg,f.GB]
  linarith only [he,hv,h.near hz hY hj,(abs_le.mp (f.grad3 z₀ hz)).1,f.law.xp]

lemma free (z₀ : q.Root s u y) : aff (f.bill s u y) Y ≤ f.pay Y i r := by
  obtain ⟨l,j,z,hj,_,hz,hY⟩ := h.form
  exact sub_nonneg.mp ((add_nonneg (mul_nonneg (f.h.R.le.trans f.h.low₁.le) hj.1)
    (mul_nonneg (mul_nonneg f.h.cover.le (sub_nonneg.mpr hj.2)) h.range.1)).trans
      (h.DC hz hY hj z₀))

lemma DA : q.ρ*q.R-q.g-10*ξ+⟪f.A-f.B,Y-f.center⟫ ≤
    f.pay Y i r-aff (origin f.A) Y := by
  have hv := h.right 0 (left_mem_Icc.mpr f.h.R.le)
  rw [f.top_aff,f.line_zero,Data.base,star] at hv
  rw [f.left_eq,inner_sub_left,inner_sub_right,inner_sub_right,Frame.center,inner_add_right,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,f.axes.aa,f.axes.ab,f.axes.ba,
    f.axes.bb,Data.offset,Data.ρ]
  linarith only [hv,show (1+q.κ*q.R)*(q.a*q.x)=(1+q.κ*q.R)*q.m by rw [f.h.rel]]

end Haven.Site

end Arc.Shield

end Coin.Trails
end PL01.Family
