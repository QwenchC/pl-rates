import Papers.TrailArcNormal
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

lemma Dtri (i j k : ℝ) : ⟪f.D,triad q.x q.m f.A f.B f.C i j k⟫=0 := by
  simp only [triad,inner_add_right,real_inner_smul_right,f.da,f.db,f.dc];ring
lemma Ttri (r i j k : ℝ) :
    ⟪f.T r,triad q.x q.m f.A f.B f.C i j k⟫=
    j*q.frac r+i*(r/q.m)+k*((1/4)*r^2/q.x) := by
  simp only [triad,inner_add_right,real_inner_smul_right,f.TA,f.TB,f.TC,Data.frac]
  have hm:=f.h.m
  have hx:=f.h.x
  field_simp
  ring
lemma Gtri (s u y i j k : ℝ) :
    ⟪f.grad s u y,triad q.x q.m f.A f.B f.C i j k⟫=
    s^2*u/q.m*j+(1+s^2*y/q.x)*k := by
  simp only [grad,inner_add_left,inner_sub_left,real_inner_smul_left,f.axes.second,f.axes.third,f.Dtri]
  ring
include f in
lemma eqn : (1/4)/q.x=q.α/q.m := by
  have hm:=f.h.m
  have hx:=f.h.x
  rw [Data.α]
  field_simp
  linarith only [f.h.rel]

lemma Tv (r : ℝ) : ⟪f.T r,f.speed⟫=1 := by
  rw [speed,drift,f.Ttri,Data.frac,Data.loss]
  linear_combination r^2*f.eqn

lemma Gv (z₀ : q.Root s u y) : 1 ≤ ⟪f.grad s u y,f.speed⟫ := by
  rw [speed,drift,f.Gtri]
  have h : s^2*y/q.x=q.a*(s^2*y)/q.m := by
    have hm:=f.h.m
    have hx:=f.h.x
    field_simp
    linear_combination -(s^2*y)*f.h.rel
  rw [h]
  have hv := div_nonneg (mul_nonneg (sq_nonneg s) (z₀.gain f.h)) f.h.m.le
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv]

end Frame

end Arc

end Coin.Trails
end PL01.Family
