import Papers.ArcWeight
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold
variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

open intervalIntegral
namespace Wing
variable (A : Wing θ x κ)
include A

lemma Bpos (hu : u∈Icc x (θ-x)) : 0<B κ x u := by
  have hi := sub_nonneg.mpr hu.1
  have h1 := div_nonneg hi κ.Kpos.le
  have h2 : (u-x)/κ.K<π/2 := (div_le_self hi A.one.le).trans_lt
    ((sub_lt_self _ A.hx).trans (A.range hu).2)
  exact add_pos_of_pos_of_nonneg (mul_pos A.sx (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],h2⟩))
    (mul_nonneg (mul_pos κ.Kpos A.cx).le
      (sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [pi_pos])))

omit A in
lemma wronskian (κ : Param) (x u : ℝ) :
    HasDerivAt (fun v => U κ x v*sin v-B κ x v*cos v) (lam κ*B κ x u*sin u) u := by
  convert ((Uder κ x u).mul (hasDerivAt_sin u)).sub ((Bder κ x u).mul
    (hasDerivAt_cos u)) using 1 <;> try rfl
  ring

lemma swing (hu : u∈Icc x (θ-x)) : B κ x u*cos u≤U κ x u*sin u := by
  have hv := increasing hu.1 (fun v _ => wronskian κ x v) (fun v hv =>
    mul_nonneg (mul_pos A.pos (A.Bpos ⟨hv.1,hv.2.trans hu.2⟩)).le
      (A.su ⟨hv.1,hv.2.trans hu.2⟩).le)
  rw [U0,B0] at hv
  linarith only [hv]

lemma B_lo (hu : u∈Icc x (θ-x)) : sin u≤B κ x u := by
  have hv := increasing (g:=fun v => B κ x v/sin v)
    (g':=fun v => (U κ x v*sin v-B κ x v*cos v)/sin v^2) hu.1
    (fun v hv => (Bder κ x v).div (hasDerivAt_sin v) (A.su ⟨hv.1,hv.2.trans hu.2⟩).ne')
    (fun v hv => div_nonneg (sub_nonneg.mpr (A.swing ⟨hv.1,hv.2.trans hu.2⟩)) (sq_nonneg _))
  rwa [B0,div_self A.sx.ne',one_le_div (A.su hu)] at hv

lemma U_hi (hu : u∈Icc x (θ-x)) : U κ x u≤cos x := by
  have hv := increasing hu.1 (fun v _ => (Uder κ x v).neg)
    (fun v hv => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr Wing.lt.le)
      (A.Bpos ⟨hv.1,hv.2.trans hu.2⟩).le))
  simpa only [Pi.neg_apply,U0,neg_le_neg_iff] using hv

lemma B_hi (hu : u∈Icc x (θ-x)) : B κ x u≤tangent x u := by
  have hv := increasing (g:=fun v => v*cos x-B κ x v)
    (g':=fun v => 1*cos x-U κ x v) hu.1
    (fun v _ => ((hasDerivAt_id' v).mul_const _).fun_sub (Bder κ x v))
    (fun v hv => by rw [one_mul];exact sub_nonneg.mpr (A.U_hi ⟨hv.1,hv.2.trans hu.2⟩))
  rw [B0] at hv
  unfold tangent
  linarith only [hv]
lemma B_le (hu : u∈Icc x (θ-x)) : B κ x u≤u := by
  apply (A.B_hi hu).trans
  unfold tangent
  linarith only [sin_le A.hx.le,mul_le_of_le_one_right (sub_nonneg.mpr hu.1) (cos_le_one x)]

end Wing
end PL01.Family.Relative.Threshold
