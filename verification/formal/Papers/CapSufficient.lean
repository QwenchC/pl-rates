import Papers.CapMoment
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

namespace Zone
variable (A : Zone θ t)
include A

lemma enough_ratio {l : ℝ} (hl : l≤1)
    (hj : l*J0 θ (θ*t) ≤ sin θ*sin (θ*t)) :
    l*(1-2*t)*R θ t<t*D θ t*W θ := by
  rcases lt_or_ge t (1/4) with he|he
  · have h := A.early_actual he
    have hs := S_pos A.H.pos A.H.lt
    have hJ := pos_of_mul_pos_right (pos_of_mul_pos_left
      ((mul_pos (mul_pos (mul_pos two_pos hs) A.xS) A.rpos).trans h) A.H.Wpos.le) A.D_pos.le
    have h2 : l*(1-2*t)*J θ t≤2*t*S θ*S (θ*t) := by
      rw [A.J_eq,mul_comm θ t] at hj
      have := A.ht;have := A.H.pos
      rw [S,S]
      field_simp
      linarith only [hj]
    apply lt_of_mul_lt_mul_left _ hJ.le
    linarith only [mul_le_mul_of_nonneg_right h2 A.rpos.le,mul_lt_mul_of_pos_left h A.ht]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left A.tsmall.le hl) A.rpos.le).trans_lt
    (A.late_actual he)

theorem enough {l : ℝ} (hl : l≤1)
    (hj : l*J0 θ (θ*t) ≤ sin θ*sin (θ*t)) :
    l*rhs θ (θ*t)<L0 θ (θ*t) := by
  have ha := A.enough_ratio hl hj
  have hh := mul_lt_mul_of_pos_left ha (mul_pos (pow_pos A.H.pos 3) A.tsmall)
  rw [A.R_eq,A.L_eq,← mul_div_assoc,div_lt_div_iff₀
    (mul_pos (mul_pos two_pos (S_pos A.H.pos A.H.lt)) A.H.Wpos)
    (mul_pos two_pos (S_pos A.H.pos A.H.lt))]
  linarith only [mul_lt_mul_of_pos_left hh (S_pos A.H.pos A.H.lt)]

end Zone

theorem sufficient (H : Region θ) (hx : 0<x) (ht : x<θ/2) {l : ℝ} (hl : l≤1)
    (hj : l*J0 θ x ≤ sin θ*sin x) : l*rhs θ x<L0 θ x := by
  have T : Zone θ (x/θ) := ⟨H,div_pos hx H.pos,(div_lt_iff₀ H.pos).mpr (by linarith only [ht])⟩
  simpa only [mul_div_cancel₀ _ H.pos.ne'] using
    T.enough hl (by simpa only [mul_div_cancel₀ _ H.pos.ne'] using hj)

end PL01.Family.Relative.Threshold
