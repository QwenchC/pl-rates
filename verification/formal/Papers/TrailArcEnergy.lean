import Papers.TrailArcAnchor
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

lemma early :
    f.revenue l i r ≤ -q.x/2-⟪f.mix i r,f.atY l i r-f.A⟫ := by
  have he := f.node_anchor h.unit r
  rw [aff] at he
  rw [revenue,aff,inner_sub_right]
  change (f.node i r).2-⟪f.mix i r,f.atY l i r⟫ ≤ _
  change (f.node i r).2-⟪f.mix i r,f.A⟫ ≤ _ at he
  linarith only [he]

lemma monotone : ‖f.atY l i r-f.A‖^2 ≤ l*⟪f.A,f.atY l i r-f.A⟫ := by
  have hl := h.left
  rw [f.left_eq] at hl
  have he : ⟪f.A-f.mix i r,f.atY l i r-f.A⟫ ≥ 0 := by
    rw [inner_sub_left,inner_sub_right f.A,f.axes.aa]
    linarith only [hl,h.early]
  rw [←real_inner_self_eq_norm_sq,inner_sub_left]
  conv_lhs => lhs; lhs; rw [atY]
  rw [inner_add_left,real_inner_smul_left]
  rw [inner_sub_left] at he
  linarith only [he]

lemma side (hl : 0 ≤ l) : ⟪f.A,f.A⟫ ≤ ⟪f.A,f.atY l i r⟫ := by
  rcases hl.eq_or_lt with hl|hl
  · have ht := h.monotone
    rw [←hl,zero_mul] at ht
    have hv := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _)))
    rw [←hl,sub_eq_zero.mp hv]
  have ht := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h.monotone) hl
  rw [inner_sub_right] at ht
  exact sub_nonneg.mp ht

lemma upper (hl : 0 ≤ l) : f.revenue l i r ≤ 0 := by
  have ha : 0 ≤ ⟪f.mix i r,f.A⟫ := by
    rw [mix,inner_add_left,real_inner_smul_left,real_inner_smul_left,f.axes.aa,f.TA]
    exact add_nonneg (mul_nonneg h.unit.1 f.h.x.le) (mul_nonneg (sub_nonneg.mpr h.unit.2)
      (mul_nonneg h.where_r.1 (div_nonneg f.h.x.le f.h.m.le)))
  have he := h.early
  rw [inner_sub_right] at he
  conv_rhs at he => rhs; lhs; rhs; rw [atY]
  rw [inner_add_right,real_inner_smul_right] at he
  have hh := sq_nonneg ‖f.mix i r-f.A‖
  rw [←real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_comm (f.mix i r) f.A,f.axes.aa] at hh
  have hu := sq_nonneg ‖f.mix i r‖
  rw [←real_inner_self_eq_norm_sq] at hu
  linarith only [hh,hu,he,mul_nonneg hl ha]

end Frame.Contact

end Arc

end Coin.Trails
end PL01.Family
