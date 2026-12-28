import Papers.CapMargin
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

def J (θ t : ℝ) := (1+t)*S (θ*(1+t))-t*S (θ*t)*S (θ*(1-2*t))
def Z (θ t : ℝ) :=
  t*S (θ*t)*V (θ*(1-2*t))+(1-2*t)*cos (θ*t)*P (θ*(1-2*t))
def gapF (θ t : ℝ) := cos (θ*t)*W θ-t*S (θ*t)*S θ*S θ
def R (θ t : ℝ) :=
  2*S θ*W θ*uPoly (θ^2) t+gapF θ t*cos (θ*t)*(1-t)*S (θ*(1-t))*Z θ t

lemma Region.Wpos (H : Region θ) : 0<W θ :=
  (loW_pos (sq_nonneg _) H.small).trans_le (W_lo H.pos)

lemma scaledF (H : Region θ) (hx : 0<t) :
    gapF θ t = (C θ*cos (θ*t)-sin (θ*t))*S θ^2/θ := by
  rw [gapF,H.cW,S,S]
  have := H.pos
  field_simp

namespace Zone
variable (A : Zone θ t)
include A

lemma gapPos : 0<gapF θ t := by
  rw [scaledF A.H A.ht]
  exact div_pos (mul_pos (A.H.margin ⟨A.X.1.le,A.X.2.le⟩)
    (sq_pos_of_pos (S_pos A.H.pos A.H.lt))) A.H.pos
lemma tsmall : 0<1-2*t := by linarith only [A.ht']
lemma tshort : 0<1-t := by linarith only [A.ht']
lemma xS : 0<S (θ*t) := S_pos A.X.1 (A.X_lt.trans A.H.lt)
lemma xS' : 0<loS ((θ*t)^2) := loS_pos (sq_nonneg _) A.X_sq
lemma yS : 0<S (θ*(1-t)) := S_pos A.Y.1 (A.Y.2.trans A.H.lt)
lemma fS : 0<S (θ*(1-2*t)) := S_pos A.T.1 (A.T.2.trans A.H.lt)
lemma fP : 0<P (θ*(1-2*t)) := P_pos A.T.1 (A.T.2.trans A.H.lt)
lemma u_pos : 0<uPoly (θ^2) t := by
  have := A.H.pos; have := A.ht; have := A.tsmall
  unfold uPoly
  positivity
lemma zpos : 0<Z θ t :=
  add_pos_of_nonneg_of_pos (mul_nonneg (mul_pos A.ht A.xS).le (V_nonneg _))
    (mul_pos (mul_pos A.tsmall A.X_c) A.fP)
lemma rpos : 0<R θ t :=
  add_pos (mul_pos (mul_pos (mul_pos two_pos (S_pos A.H.pos A.H.lt)) A.H.Wpos) A.u_pos)
    (mul_pos (mul_pos (mul_pos (mul_pos A.gapPos A.X_c) A.tshort) A.yS) A.zpos)

lemma J_lower : loJ (θ^2) t≤J θ t := by
  unfold J loJ
  simp only [← mul_pow]
  apply sub_le_sub
  · exact mul_le_mul_of_nonneg_left (S_lo A.plus.1) (by have := A.ht;positivity)
  gcongr
  all_goals first | exact S_hi A.X.1 | exact S_hi A.T.1 | exact A.ht.le | exact A.fS.le |
    exact A.xS.le | exact A.fS.le.trans (S_hi A.T.1) | exact A.xS.le.trans (S_hi A.X.1) |
    exact mul_nonneg A.ht.le (A.xS.le.trans (S_hi A.X.1))

end Zone
end PL01.Family.Relative.Threshold
