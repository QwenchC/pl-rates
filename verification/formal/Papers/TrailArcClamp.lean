import Papers.TrailArcIVT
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

lemma active (hr : r ∈ Icc (0:ℝ) q.R) (hi : i=f.weight l r) :
    aff (origin f.A) (f.atY l i r) ≤ f.revenue l i r ∧
    aff (f.line r) (f.atY l i r) ≤ f.revenue l i r := by
  have hu : i ∈ Icc (0:ℝ) 1 := hi.symm ▸ f.weight_mem l r
  have hc := clip_sign (x:=f.gap l r) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (f.nonzero hr))) hi
  have he := f.gap_eq l i r
  rw [revenue,node,combine]
  constructor
  · rcases hu.2.eq_or_lt with ha|ha
    · rw [ha];ring_nf;exact le_rfl
    have hp : aff (origin f.A) (f.atY l i r) ≤ aff (f.line r) (f.atY l i r) := by
      linarith only [he,hc.1 ha]
    linarith only [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hu.2)]
  · rcases hu.1.eq_or_lt with ha|ha
    · rw [←ha];ring_nf;exact le_rfl
    have hp : aff (f.line r) (f.atY l i r) ≤ aff (origin f.A) (f.atY l i r) := by
      linarith only [he,hc.2 ha]
    linarith only [mul_le_mul_of_nonneg_left hp hu.1]

lemma quadratic (l i r : ℝ) :
    ⟪f.w,f.atY l i r-f.center⟫=q.α*i+(1-i)*r*(q.nw+r*q.ww) := by
  simp only [atY,mix,center,inner_add_right,inner_sub_right,real_inner_smul_right,f.wa,f.wb,f.TW]
  ring
lemma diff (r s : ℝ) (Y : E) :
    aff (f.line r) Y-aff (f.line s) Y=
      (s-r)*f.slope r Y+(s-r)^2*⟪f.w,Y-f.center⟫ := by
  rw [f.right_eq,f.right_eq,slope]
  simp only [T,inner_add_left,real_inner_smul_left]
  ring
lemma minimum (hr : r ∈ Icc (0:ℝ) q.R) (hi : i ∈ Icc (0:ℝ) 1)
    (hh : 0 ≤ (s-r)*f.slope r (f.atY l i r)) :
    aff (f.line s) (f.atY l i r) ≤ aff (f.line r) (f.atY l i r) := by
  rw [←sub_nonneg,f.diff,f.quadratic]
  have ha := f.h.ap
  have hn := f.h.np
  have hw := f.h.wp2
  have he := hr.1
  have hx := hi.1
  have ht := sub_nonneg.mpr hi.2
  exact add_nonneg hh (by positivity)

theorem contact (l : ℝ) : ∃ i r, f.Contact l i r := by
  have ht : Continuous f.T := by unfold T;fun_prop
  have hi := f.continuous_weight l
  have hv : ContinuousOn (fun r => f.slope r (f.atY l (f.weight l r) r)) (Icc 0 q.R) := by
    simp only [slope,atY,mix]
    fun_prop
  obtain ⟨r,hr,he,hg⟩ := interval_critical f.h.R.le hv
  have hb := f.active (l:=l) hr rfl
  exact ⟨_,r,f.weight_mem l r,hr,hb.1,
    fun s hs => (f.minimum hr (f.weight_mem l r) (hg s hs)).trans hb.2,
    fun _ => he⟩

end Frame

end Arc

end Coin.Trails
end PL01.Family
