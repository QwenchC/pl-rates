import Papers.TrailArcContact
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

lemma line_zero (Y : E) : aff (f.line 0) Y=q.base+q.m-⟪f.B,Y⟫ := by
  rw [f.right_eq]
  rw [show f.T 0=f.B by simp [T],center,inner_sub_right,inner_add_right,
    real_inner_smul_right,f.axes.ba,f.axes.bb]
  ring
lemma center_dot (r : ℝ) :
    ⟪f.T r,f.center-f.A⟫=q.m+q.κ*q.R*r-q.α*r^2 := by
  rw [center,inner_sub_right,inner_add_right,real_inner_smul_right,f.TA,f.TB,Data.loss,Data.offset]
  have hm := f.h.m
  field_simp
  linear_combination r*(1+q.κ*q.R)*f.h.rel
lemma line_anchor (r : ℝ) : aff (f.line r) f.A ≤ -q.x/2 := by
  rw [f.right_eq,←neg_sub f.center,inner_neg_right,f.center_dot,Data.base,star]
  have he := (eq_div_iff (by have := f.h.a; positivity)).mp f.h.alloc
  have ha := f.h.a
  have hk := f.h.kp
  have hv : 0 ≤ q.g-q.κ*q.R*r+q.α*r^2 := by
    apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < 2*(1+q.a))
    rw [←f.h.ak]
    linarith only [he,mul_nonneg hk.le (sq_nonneg (q.R-(1+q.a)*r))]
  linarith only [hv]

lemma node_anchor (hi : i ∈ Icc (0:ℝ) 1) (r : ℝ) :
    aff (f.node i r) f.A ≤ -q.x/2 := by
  rw [node,combine,f.left_eq,f.axes.aa]
  linarith only [mul_le_mul_of_nonneg_left (f.line_anchor r) (sub_nonneg.mpr hi.2)]

lemma initial : f.Contact 0 1 0 := by
  have he : f.atY 0 1 0=f.A := by simp [atY,mix]
  refine ⟨right_mem_Icc.mpr zero_le_one,left_mem_Icc.mpr f.h.R.le,?_,?_,
    fun h => (lt_irrefl _ h).elim⟩
  · simp [revenue,node,combine]
  intro s _
  rw [revenue,node,combine,he,f.left_eq,f.axes.aa]
  linarith only [f.line_anchor s]

lemma initial_value : f.revenue 0 1 0=EA f.A := by
  rw [revenue,node,combine]
  simp [atY,mix,aff,origin]

end Frame

end Arc

end Coin.Trails
end PL01.Family
