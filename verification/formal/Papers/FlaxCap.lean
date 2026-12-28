import Papers.FlaxBase
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {s : ℝ} {V : ℝ → Point Delta.cfg} {Y : Delta.Data}
namespace Delta.Data.Good
variable (H : Y.Good)
include H

lemma comp : Y.k^2<1/Y.S := by
  have hx := H.x
  have hs := H.S
  have hy := H.y
  have hm := H.mon
  have hh : Y.S=Y.B+Y.d*Y.x := rfl
  have he : Y.y^2-Y.S*(1-Y.x)^2=Y.x*(Y.mon+Y.x*Y.less) := by
    rw [H.y2,Data.mon,Data.c,Data.less]
    linear_combination (norm:=ring) -hh
  rw [Data.k,div_pow]
  exact (div_lt_div_iff₀ (sq_pos_of_pos hy) hs).mpr (by
    linarith [mul_pos hx (add_pos_of_nonneg_of_pos H.mon (mul_pos hx H.less))])
lemma W2_inv : 1/Y.W2=1+1/Y.S := by
  have hs := H.S
  rw [Data.W2]
  field_simp
  ring
lemma h_inv : 1+1/Y.S<1/Y.R2 :=
  H.W2_inv ▸ one_div_lt_one_div_of_lt H.R_pos H.smaller
lemma alpha : 0<Y.α := Real.sqrt_pos.mpr (by linarith [H.h_inv,one_div_pos.mpr H.S])
lemma a_sq : Y.α^2=1/Y.R2-1 := Real.sq_sqrt (Real.sqrt_pos.mp H.alpha).le
lemma a_back : Y.R2=1/(1+Y.α^2) := by rw [H.a_sq,add_sub_cancel,one_div_one_div]
lemma small_k : Y.k<Y.α := by
  apply (sq_lt_sq₀ H.k.le H.alpha.le).mp
  rw [H.a_sq]
  linarith [H.comp,H.h_inv]
lemma kr : 0<Y.Kr := by
  have he : Y.Kr=√(1/Y.R2-1/Y.W^2) := by rw [Y.Wsq,sq];rfl
  rw [he,Y.W_inv,Real.sqrt_pos]
  linarith [H.comp,H.h_inv]
lemma kr_sq : Y.Kr^2=1/Y.R2-(1+Y.k^2) := by
  have he : Y.Kr=√(1/Y.R2-1/Y.W^2) := by rw [Y.Wsq,sq];rfl
  rw [he,Y.W_inv,Real.sq_sqrt (by linarith [H.comp,H.h_inv])]
lemma kr_len : Y.α^2=Y.k^2+Y.Kr^2 := by rw [H.a_sq,H.kr_sq];ring

lemma diff : (1/Y.z)^2-Y.Kr^2=
    Y.e*(Y.D*(Y.tau+Y.t)+Y.S*(Y.e*2)/(Y.r2*Y.R2)) := by
  have hr := H.r_pos
  have hR := H.R_pos
  have h : 1/Y.r2-1/Y.R2=Y.e*(Y.S*(Y.e*2)/(Y.r2*Y.R2)) := by
    field_simp
    linarith [Y.R_eq]
  rw [div_pow,one_pow,H.z2,H.kr_sq,← H.pole]
  rw [show 1/Y.r2=1/Y.B+1/Y.C+Y.t^2 by rw [Y.r_eq,one_div_one_div]] at h
  linear_combination (norm:=ring) h+(Y.tau+Y.t)*slide (Y:=Y)
lemma cap_upper : Y.Kr<1/Y.z := by
  have hp := H.diff
  have h : 0<Y.e*(Y.D*(Y.tau+Y.t)+Y.S*(Y.e*2)/(Y.r2*Y.R2)) :=
    mul_pos H.pos (add_pos (mul_pos H.D (add_pos H.tau H.t))
      (div_pos (mul_pos H.S (mul_pos H.pos two_pos)) (mul_pos H.r_pos H.R_pos)))
  exact (sq_lt_sq₀ H.kr.le (one_div_pos.mpr H.z).le).mp (by linarith)
lemma cap_gap : 1/Y.z-Y.Kr=Y.e*Y.gapK := by
  have hp := add_pos (one_div_pos.mpr H.z) H.kr
  rw [Data.gapK,← mul_div_assoc,eq_div_iff hp.ne']
  linarith [H.diff]
end Delta.Data.Good

end PL01.Family.TwoQuery.Slate
