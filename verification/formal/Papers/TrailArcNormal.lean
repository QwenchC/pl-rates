import Papers.TrailArcProducts
import Papers.TrailArcRoots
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

lemma GA (s u y : ℝ) : ⟪f.grad s u y,f.A⟫=0 := by
  simp only [grad,inner_add_left,inner_sub_left,real_inner_smul_left,f.axes.ba,f.axes.ca,f.da];ring
lemma GB (s u y : ℝ) : ⟪f.grad s u y,f.B⟫=s^2*u := by
  simp only [grad,inner_add_left,inner_sub_left,real_inner_smul_left,f.axes.bb,f.axes.cb,f.db]
  rw [div_mul_cancel₀ _ f.h.m.ne'];ring
lemma GC (s u y : ℝ) : ⟪f.grad s u y,f.C⟫=q.x+s^2*y := by
  simp only [grad,inner_add_left,inner_sub_left,real_inner_smul_left,f.axes.bc,f.axes.cc,f.dc]
  rw [add_mul,div_mul_cancel₀ _ f.h.x.ne'];ring
lemma GD (s u y : ℝ) : ⟪f.grad s u y,f.D⟫= -W q.a*s*q.κ := by
  simp only [grad,inner_add_left,inner_sub_left,real_inner_smul_left,f.bd,f.cd,f.dd];ring

lemma GT (s u y r : ℝ) : ⟪f.grad s u y,f.T r⟫=
    s^2*u*q.frac r+(1+s^2*y/q.x)*(r^2*(1/4))-W q.a*s*(r*q.κ) := by
  rw [real_inner_comm (f.T r),grad,inner_sub_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,f.TB,f.TC,f.TD]
  unfold Data.frac
  have hm := f.h.m
  field_simp
theorem normal (z₀ : q.Root s u y) : ⟪f.grad s u y,f.T s⟫=0 := by
  rw [f.GT,mul_assoc (s^2) u,z₀.multiply f.h]
  linear_combination -s^2*f.h.wk

lemma GG (s u y : ℝ) :
    ⟪f.grad s u y,f.grad s u y⟫=q.x+2*s^2*y+s^2*(W q.a/2)+
      s^4*(u^2/q.m+y^2/q.x) := by
  conv_lhs => rhs;rw [grad]
  rw [inner_sub_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,f.GB,f.GC,f.GD]
  have hv : W q.a^2*q.κ=W q.a/2 := by linear_combination W q.a*f.h.wk
  rw [←hv]
  have hm:=f.h.m
  have hx:=f.h.x
  field_simp
  ring

theorem height (z₀ : q.Root s u y) :
    -q.cost+⟪f.grad s u y,f.grad s u y⟫/2=q.base+⟪f.grad s u y,f.B⟫ := by
  rw [f.GG,f.GB,Data.cost,Data.base,star]
  have he := z₀.fixed
  rw [Data.rhs] at he
  linear_combination s^2*he

end Frame

end Arc

end Coin.Trails
end PL01.Family
