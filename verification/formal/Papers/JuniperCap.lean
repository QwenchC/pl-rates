import Papers.JuniperLevel
import Papers.JettyPaths
import Papers.FlaxMatrix
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {a b c d e f g h k l m p q r s t u v w x y z A B C K L V W R α β γ τ o : ℝ}
variable {Y : Delta.Data} {r' s' P T η D : ℝ}
namespace Delta.Data.Good
variable (H : Y.Good)
include H

lemma width0 : 0<√Y.W2 := Real.sqrt_pos.mpr (H.R_pos.trans H.smaller)
lemma width_sq : (√Y.W2)^2=Y.W2 := Real.sq_sqrt (H.R_pos.trans H.smaller).le
lemma end0 : 0<Y.K := Real.sqrt_pos.mpr (sub_pos.mpr (one_div_lt_one_div_of_lt H.R_pos H.smaller))
lemma end_sq : Y.K^2=1/Y.R2-1/Y.W2 := Real.sq_sqrt (Real.sqrt_pos.mp H.end0).le
lemma end_lower : Y.K<Y.Kr := by
  apply (sq_lt_sq₀ H.end0.le H.kr.le).mp
  rw [H.end_sq,H.W2_inv,H.kr_sq]
  linarith [H.comp]
lemma end_gap : Y.Kr^2-Y.K^2=Y.e*(Y.X*(Y.mon+Y.x*Y.less)/(Y.y*(Y.y*Y.S))) := by
  have hy := H.y
  have hs := H.S
  have he : Y.y^2-Y.S*(1-Y.x)^2=Y.x*(Y.mon+Y.x*Y.less) := by
    rw [H.y2,Data.mon,Data.c,Data.less]
    have hh : Y.S=Y.B+Y.d*Y.x := rfl
    linear_combination -hh
  rw [H.end_sq,H.kr_sq,H.W2_inv,Data.k]
  rw [show 1/Y.R2-(1+((1-Y.x)/Y.y)^2)-(1/Y.R2-(1+1/Y.S))=1/Y.S-((1-Y.x)/Y.y)^2 by ring]
  rw [← mul_div_assoc,← mul_assoc Y.e,show Y.e*Y.X=Y.x from rfl,← he]
  field_simp
lemma end_slope : 1/Y.z-Y.K=Y.e*Y.gapU := by
  have hp := add_pos H.end0 (one_div_pos.mpr H.z)
  rw [Data.gapU,← mul_div_assoc,eq_div_iff hp.ne']
  linear_combination H.diff + H.end_gap
lemma R_sq : Y.row.R^2=Y.R2 := H.frame.Rsq
lemma r_sq : Y.row.r^2=Y.r2 := H.frame.rsq
omit H in
lemma posR : 0<Y.row.R := reach_pos one_pos _
lemma posr : 0<Y.row.r := reach_pos H.b _
lemma sorted : Y.row.r≤Y.row.R := by
  apply (sq_le_sq₀ H.posr.le posR.le).mp
  rw [H.r_sq,H.R_sq,Y.R_eq]
  exact le_add_of_nonneg_right (by have := H.S; positivity)
lemma left_at : Pattern.reach (√Y.W2) Y.K=Y.row.R := by
  apply reach_eq H.width0 (posR (Y:=Y))
  rw [H.width_sq,H.end_sq,H.R_sq];ring
lemma zU_eq : Y.zU=zig (√Y.W2) Y.gapU (1/Y.z) Y.K := by
  rw [Data.zU,zig,H.width_sq];ring_nf
end Delta.Data.Good
namespace Delta.Data.Solved
variable (H : Y.Solved)
include H

lemma exact_bill : bill Y.z (√Y.W2) Y.row.R=Y.e^2*Y.F := by
  rw [← H.left_at,bill_end H.z H.width0 ⟨H.end0.le,(H.end_lower.trans H.cap_upper).le⟩,
    sag_scaled H.width0 (one_div_pos.mpr H.z).le H.end0.le H.end_slope H.zU_eq H.small_U,
    H.left_at,H.R_sq,Y.totalF];ring
lemma cheap (ha : 0≤Y.allow) : Y.r2/2≤Y.row.R^2/2-bill Y.z (√Y.W2) Y.row.R := by
  unfold Data.allow at ha
  rw [H.exact_bill,H.R_sq,Y.R_eq]
  linarith [mul_nonneg (sq_nonneg Y.e) ha]
end Delta.Data.Solved

end PL01.Family.TwoQuery.Slate
