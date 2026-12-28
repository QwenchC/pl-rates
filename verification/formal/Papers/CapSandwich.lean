import Papers.CapProducts
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

lemma pair {a b c d : ℝ} (ha : 0<a) (hb : 0≤b) (h : a≤c) (h' : b≤d) : a*b≤c*d :=
  mul_le_mul h h' hb (ha.le.trans h)
namespace Zone
variable (A : Zone θ t)
include A

lemma F_upper : gapF θ t≤hiF (θ^2) t := by
  unfold gapF hiF
  rw [← mul_pow]
  apply sub_le_sub (pair A.X_c A.H.Wpos.le (cos_hi A.X.1) (W_hi A.H.pos))
  have hs := loS_pos (sq_nonneg _) A.H.small
  exact pair (mul_pos (mul_pos A.ht A.xS') hs) hs.le
    (pair (mul_pos A.ht A.xS') hs.le (mul_le_mul_of_nonneg_left (S_lo A.X.1) A.ht.le)
      (S_lo A.H.pos)) (S_lo A.H.pos)
lemma Z_upper : Z θ t≤hiZ (θ^2) t := by
  unfold Z hiZ
  simp only [← mul_pow]
  exact add_le_add
    (pair (mul_pos A.ht A.xS) (V_nonneg _)
      (mul_le_mul_of_nonneg_left (S_hi A.X.1) A.ht.le) (V_hi A.T.1))
    (pair (mul_pos A.tsmall A.X_c) A.fP.le
      (mul_le_mul_of_nonneg_left (cos_hi A.X.1) A.tsmall.le) (P_hi A.T.1))
lemma R_upper : R θ t≤hiR (θ^2) t := by
  unfold R hiR
  rw [← mul_pow,← mul_pow]
  have hs := S_pos A.H.pos A.H.lt
  have h1 := pair (mul_pos two_pos hs) A.H.Wpos.le
    (mul_le_mul_of_nonneg_left (S_hi A.H.pos) two_pos.le) (W_hi A.H.pos)
  have h2 := pair A.gapPos A.X_c.le A.F_upper (cos_hi A.X.1)
  have h3 := mul_le_mul_of_nonneg_right h2 A.tshort.le
  have h4 := pair (mul_pos (mul_pos A.gapPos A.X_c) A.tshort) A.yS.le h3 (S_hi A.Y.1)
  exact add_le_add (mul_le_mul_of_nonneg_right h1 A.u_pos.le)
    (pair (mul_pos (mul_pos (mul_pos A.gapPos A.X_c) A.tshort) A.yS) A.zpos.le h4 A.Z_upper)

lemma D_pos : 0<D θ t := (loD_pos (sq_nonneg _) A.H.small A.ht.le A.ht').trans_le
  (D_lo A.H.pos A.ht A.ht')

lemma early_actual (ht : t<1/4) :
    2*S θ*S (θ*t)*R θ t<D θ t*J θ t*W θ := by
  have h := early_sign (sq_pos_of_pos A.H.pos) A.H.small A.ht ht
  rw [early,← mul_pow,sub_pos] at h
  have hs := S_pos A.H.pos A.H.lt
  have h1 := pair (mul_pos two_pos hs) A.xS.le
    (mul_le_mul_of_nonneg_left (S_hi A.H.pos) two_pos.le) (S_hi A.X.1)
  have h2 := pair (mul_pos (mul_pos two_pos hs) A.xS) A.rpos.le h1 A.R_upper
  have hd := loD_pos (sq_nonneg _) A.H.small A.ht.le A.ht'
  have hw := loW_pos (sq_nonneg _) A.H.small
  have hj : 0<loJ (θ^2) t := by
    have h0 := ((mul_pos (mul_pos (mul_pos two_pos hs) A.xS) A.rpos).trans_le h2).trans h
    exact pos_of_mul_pos_right (pos_of_mul_pos_left h0 hw.le) hd.le
  exact (h2.trans_lt h).trans_le
    (pair (mul_pos hd hj) hw.le (pair hd hj.le (D_lo A.H.pos A.ht A.ht') A.J_lower) (W_lo A.H.pos))

lemma late_actual (ht : 1/4≤t) : (1-2*t)*R θ t<t*D θ t*W θ := by
  have h := late_sign (sq_pos_of_pos A.H.pos) A.H.small ht A.ht'
  have hd := loD_pos (sq_nonneg _) A.H.small A.ht.le A.ht'
  exact ((mul_le_mul_of_nonneg_left A.R_upper A.tsmall.le).trans_lt (sub_pos.mp h)).trans_le
    (pair (mul_pos A.ht hd) (loW_pos (sq_nonneg _) A.H.small).le
      (mul_le_mul_of_nonneg_left (D_lo A.H.pos A.ht A.ht') A.ht.le) (W_lo A.H.pos))

end Zone
end PL01.Family.Relative.Threshold
