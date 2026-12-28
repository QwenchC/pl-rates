import Papers.TrailArcFrame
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
namespace Frame
variable (f : Frame Z q)

lemma wn : ⟪f.w,f.n⟫=q.nw := by
  rw [n,inner_add_right,real_inner_smul_right,inner_sub_right,f.wa,f.wb,f.wd,Data.nw]
  ring
lemma ww : ⟪f.w,f.w⟫=q.ww := by
  conv_lhs => rhs; rw [w]
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,f.wc,f.wb,Data.ww]
  ring

lemma TA (r : ℝ) : ⟪f.T r,f.A⟫=r*(q.x/q.m) := by
  simp only [T,inner_add_left,real_inner_smul_left,f.axes.ba,f.na,f.wa];ring
lemma TB (r : ℝ) : ⟪f.T r,f.B⟫=q.m-q.loss r := by
  simp only [T,inner_add_left,real_inner_smul_left,f.axes.bb,f.nb,f.wb,Data.loss];ring
lemma TC (r : ℝ) : ⟪f.T r,f.C⟫=r^2*(1/4) := by
  simp only [T,inner_add_left,real_inner_smul_left,f.axes.bc,f.nc,f.wc];ring
lemma TD (r : ℝ) : ⟪f.T r,f.D⟫=r*q.κ := by
  simp only [T,inner_add_left,real_inner_smul_left,f.bd,f.nd,f.wd];ring
lemma TW (r : ℝ) : ⟪f.w,f.T r⟫= -q.α+r*(q.nw+r*q.ww) := by
  simp only [T,inner_add_right,real_inner_smul_right,f.wb,f.wn,f.ww];ring
lemma dotB (r : ℝ) : ⟪f.B,f.T r⟫=q.m-q.loss r := (real_inner_comm _ _).trans (f.TB r)
lemma dotA (r : ℝ) : ⟪f.A,f.T r⟫=r*(q.x/q.m) := (real_inner_comm _ _).trans (f.TA r)
lemma dotD (r : ℝ) : ⟪f.D,f.T r⟫=r*q.κ := (real_inner_comm _ _).trans (f.TD r)
lemma nonzero (hr : r ∈ Icc (0:ℝ) q.R) : f.A-f.T r ≠ 0 := by
  intro he
  have hv := f.axes.ab
  rw [sub_eq_zero.mp he,f.TB] at hv
  have hm := mul_pos f.h.m (f.h.frac_pos hr)
  rw [Data.frac,mul_sub,mul_one,mul_div_cancel₀ _ f.h.m.ne',hv] at hm
  exact lt_irrefl _ hm
lemma perp (l i r : ℝ) : Perp Z (f.atY l i r) := by
  have hn : Perp Z f.n := ((f.axes.az.sub f.axes.bz).smul _).add f.dz
  have hw : Perp Z f.w := (f.axes.cz.smul _).sub (f.axes.bz.smul _)
  have ht : Perp Z (f.T r) := (f.axes.bz.add (hn.smul _)).add (hw.smul _)
  exact (f.axes.az.smul _).add ((f.axes.az.smul _).add (ht.smul _))

end Frame

end Arc

end Coin.Trails
end PL01.Family
