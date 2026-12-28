import Papers.TrailArcSigns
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

namespace Data
variable (q : Data)
def up (s y : ℝ) := (1/4)*(1-s^2*y/q.x)/q.frac s
def rhs (s u y : ℝ) := u-W q.a/4-s^2/2*(u^2/q.m+y^2/q.x)

structure Root (s u y : ℝ) : Prop where
  where_s : s ∈ Icc (0:ℝ) q.R
  where_u : u ∈ Icc (1/4:ℝ) q.cap
  where_y : y ∈ Icc (-2:ℝ) 0
  relation : u=q.up s y
  fixed : y=q.rhs s u y
end Data
variable {q : Data} {s u y i j b x k : ℝ}
namespace Data.Good
variable (h : q.Good)
include h

lemma up_mem (hs : s ∈ Icc (0:ℝ) q.R) (hy : y ∈ Icc (-2:ℝ) 0) :
    q.up s y ∈ Icc (1/4:ℝ) q.cap := by
  obtain ⟨hl,hr⟩ := h.delta_range hs
  have hv : 0 ≤ (1:ℝ)/4*(1+2*q.R^2/q.x) := by have := h.x; positivity
  unfold up cap
  constructor
  · rw [le_div_iff₀ (h.frac_pos hs)]
    linarith only [hr,div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (sq_nonneg s) hy.2) h.x.le]
  refine div_le_div₀ hv ?_ h.delta hl
  have ht := pow_le_pow_left₀ hs.1 hs.2 2
  have hp : -(s^2*y) ≤ 2*q.R^2 := by linarith only [ht,mul_le_mul_of_nonneg_left hy.1 (sq_nonneg s)]
  have he := div_le_div_of_nonneg_right hp h.x.le
  rw [neg_div] at he
  linarith only [he]

lemma quad (hu : u ∈ Icc (1/4:ℝ) q.cap) (hy : y ∈ Icc (-2:ℝ) 0) :
    u^2/q.m+y^2/q.x ≤ q.Q := by
  apply add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith [hu.1]) hu.2 2) h.m.le)
  exact div_le_div_of_nonneg_right (by nlinarith only [hy.1,hy.2]) h.x.le

lemma rhs_mem (hs : s ∈ Icc (0:ℝ) q.R) (hu : u ∈ Icc (1/4:ℝ) q.cap)
    (hy : y ∈ Icc (-2:ℝ) 0) : q.rhs s u y ∈ Icc (-2:ℝ) 0 := by
  have hp := h.x
  have hm := h.m
  have hk : 0 ≤ u^2/q.m+y^2/q.x := by positivity
  have he := mul_le_mul (pow_le_pow_left₀ hs.1 hs.2 2) (h.quad hu hy) hk (sq_nonneg q.R)
  unfold rhs
  exact ⟨by linarith only [he,h.bottom,hu.1],
    by linarith only [hu.2,h.top,mul_nonneg (sq_nonneg s) hk]⟩

theorem root (hs : s ∈ Icc (0:ℝ) q.R) : ∃ u y, q.Root s u y := by
  let f := fun y => y-q.rhs s (q.up s y) y
  have hc : Continuous f := by unfold f rhs up;fun_prop
  have hl := h.rhs_mem hs (h.up_mem hs (left_mem_Icc.mpr (by norm_num))) (left_mem_Icc.mpr (by norm_num))
  have hu := h.rhs_mem hs (h.up_mem hs (right_mem_Icc.mpr (by norm_num))) (right_mem_Icc.mpr (by norm_num))
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc (by norm_num : (-2:ℝ) ≤ 0) hc.continuousOn
    (show (0:ℝ) ∈ Icc (f (-2)) (f 0) from ⟨sub_nonpos.mpr hl.1,sub_nonneg.mpr hu.2⟩)
  exact ⟨_,y,hs,h.up_mem hs hy,hy,rfl,sub_eq_zero.mp he⟩

end Data.Good

end Arc

end Coin.Trails
end PL01.Family
