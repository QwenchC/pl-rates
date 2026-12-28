import Papers.TrailArcEnergy
import Papers.TrailArcCross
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

namespace Arc
open Seeds
variable {q : Data} {s u y i j b x k : ℝ}
variable {Z : Set E}
namespace Frame.Contact
variable {f : Frame Z q} (h : f.Contact l i r)
include h

lemma i0 : 0 ≤ 1-i := sub_nonneg.mpr h.unit.2

lemma reserve : q.base+q.m*i+(1-i)*r ≤ f.revenue l i r := by
  have hv := h.right 0 (left_mem_Icc.mpr f.h.R.le)
  rw [f.line_zero] at hv
  simp only [atY,mix,inner_add_right,real_inner_smul_right,f.axes.ba,f.dotB,Data.loss] at hv
  linarith only [hv,mul_nonneg h.i0 (mul_nonneg f.h.ap.le (sq_nonneg r))]

lemma lower : q.base ≤ f.revenue l i r := by
  linarith only [h.reserve,mul_nonneg h.i0 h.where_r.1,mul_nonneg f.h.m.le h.unit.1]

lemma DC (z₀ : q.Root s u y) :
    q.low*i+q.fc*(1-i)*r ≤ f.revenue l i r-aff (f.exit s u y) (f.atY l i r) := by
  have he := mul_le_mul_of_nonneg_left (f.cross h.where_r z₀) h.i0
  have hv := mul_le_mul_of_nonneg_right z₀.ub h.unit.1
  simp only [aff,exit,f.height z₀,Data.low]
  have hg : ⟪f.grad s u y,f.atY l i r⟫=(1-i)*⟪f.grad s u y,f.T r⟫ := by
    simp only [atY,mix,inner_add_right,real_inner_smul_right,f.GA]
    ring
  rw [hg,f.GB]
  linarith only [he,hv,h.reserve]

lemma free (z₀ : q.Root s u y) :
    aff (f.exit s u y) (f.atY l i r) ≤ f.revenue l i r :=
  sub_nonneg.mp ((add_nonneg (mul_nonneg (f.h.R.le.trans f.h.low₁.le) h.unit.1)
    (mul_nonneg (mul_nonneg f.h.cover.le h.i0) h.where_r.1)).trans (h.DC z₀))

lemma DA : q.ρ*q.R-q.g+⟪f.A-f.B,f.atY l i r-f.center⟫ ≤
    f.revenue l i r-aff (origin f.A) (f.atY l i r) := by
  have hv := h.right 0 (left_mem_Icc.mpr f.h.R.le)
  rw [f.line_zero,Data.base,star] at hv
  rw [f.left_eq,inner_sub_left,inner_sub_right,inner_sub_right,center,inner_add_right,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,f.axes.aa,f.axes.ab,f.axes.ba,
    f.axes.bb,Data.offset,Data.ρ]
  linarith only [hv,show (1+q.κ*q.R)*(q.a*q.x)=(1+q.κ*q.R)*q.m by rw [f.h.rel]]

end Frame.Contact

end Arc

end Coin.Trails
end PL01.Family
