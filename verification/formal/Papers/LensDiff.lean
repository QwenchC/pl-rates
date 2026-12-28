import Papers.TraceLens
/-! Differential identities on the half-open time interval. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}

namespace Lens
variable (H : Lens a l d T)
include H

lemma db (h : t ∈ Ico (0:ℝ) T) :
    HasDerivAt (bar a l d) (-(a*(a-l)*t)/bar a l d t) t := by
  have hp := sub_pos.mpr (H.valid_lt h)
  convert ((((hasDerivAt_id' t).pow 2).const_mul (a*(a-l))).const_sub d).sqrt hp.ne' using 1
  all_goals try rfl
  simp only [Pi.pow_apply,bar]
  have hn := (sqrt_pos.mpr hp).ne'
  field_simp;ring

lemma dθ (h : t ∈ Ico (0:ℝ) T) :
    HasDerivAt (theta a l d) (a*gain a l/bar a l d t) t := by
  have hx := H.in_range (Ico_subset_Icc_self h)
  have hs : a*gain a l*t/√d ≠ 1 := by
    have hs := (div_lt_one H.pos).mpr (H.valid_lt h)
    rw [← H.sq_ratio] at hs
    intro hh;rw [hh] at hs;linarith
  have hc := H.cos_eq (Ico_subset_Icc_self h)
  rw [theta,cos_arcsin] at hc
  have hn := (H.bp h).ne'
  have hy := (sqrt_pos.mpr H.pos).ne'
  convert (hasDerivAt_arcsin (by linarith [hx.1] : a*gain a l*t/√d ≠ -1) hs).comp t
    (((hasDerivAt_id' t).const_mul (a*gain a l)).div_const (√d)) using 1
  all_goals try rfl
  rw [hc];field_simp

lemma dphase (h : t ∈ Ico (0:ℝ) T) :
    HasDerivAt (phase a l d) (-(a-l)/bar a l d t) t := by
  convert ((H.dθ h).const_mul (gain a l)).neg using 1
  all_goals try rfl
  have hn := (H.bp h).ne'
  field_simp
  linear_combination H.ks

lemma dray (h : t ∈ Ico (0:ℝ) T) :
    HasDerivAt (fun t => ray (phase a l d t)) ((-(a-l)/bar a l d t) • aim a l d t) t :=
  (ray_d _).scomp t (H.dphase h)

lemma daim (h : t ∈ Ico (0:ℝ) T) :
    HasDerivAt (aim a l d) (((a-l)/bar a l d t) • ray (phase a l d t)) t := by
  have hv := (side_d _).scomp t (H.dphase h)
  rw [neg_div,neg_smul,smul_neg,neg_neg] at hv
  exact hv

end Lens

end Interp.Anchor
end PL01.Family
