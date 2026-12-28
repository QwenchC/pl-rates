import Papers.FlaxSigns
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

lemma x : 0<Y.x := mul_pos H.pos H.X
lemma xu : Y.x<1 := H.xB.trans H.B1
lemma side : Y.x*Y.x<Y.B := (mul_lt_of_lt_one_right H.x H.xu).trans H.xB
lemma y : 0<Y.y := Real.sqrt_pos.mpr (sub_pos.mpr H.side)
lemma y2 : Y.y^2=Y.B-Y.x^2 := by rw [Data.y,Real.sq_sqrt (sub_pos.mpr H.side).le,sq]
lemma o : 0<Y.o := div_pos H.y H.b
lemma k : 0<Y.k := div_pos (sub_pos.mpr H.xu) H.y
lemma W : 0<Y.W := Real.sqrt_pos.mpr (one_div_pos.mpr (add_pos one_pos (mul_pos H.k H.k)))
lemma beta : 0<Y.β := Real.sqrt_pos.mpr (add_pos (one_div_pos.mpr H.C) (mul_pos H.t H.t))
lemma beta_sq : Y.β^2=Y.t^2+1/Y.C := by
  rw [Data.β,Real.sq_sqrt (add_pos (one_div_pos.mpr H.C) (mul_pos H.t H.t)).le];ring
lemma r_alt : Y.r2=1/(1/Y.B+Y.β^2) := by rw [Y.r_eq,H.beta_sq];ring
lemma cent : Y.x+Y.y*Y.k=1 := by rw [Data.k,mul_div_cancel₀ _ H.y.ne'];ring
lemma ang : Y.x/Y.B+Y.tau*Y.o=1 := by rw [Data.tau,div_mul_cancel₀ _ H.o.ne'];ring
lemma before : Y.t<Y.tau := sub_lt_self _ (mul_pos H.pos H.D)
lemma tau : 0<Y.tau := H.t.trans H.before
omit H in
lemma slide : Y.tau-Y.t=Y.e*Y.D := by rw [Data.t,sub_sub_cancel]
lemma pole : 1/Y.B+Y.tau^2=1+Y.k^2 := by
  have hb := H.B
  have h := H.b
  have hy := H.y
  rw [Data.tau,Data.o,Data.k]
  field_simp
  rw [H.y2,H.b2]
  ring
lemma smaller : Y.R2<Y.W2 := sub_pos.mp H.wr
lemma Spos : 0<Y.W2 := H.R_pos.trans H.smaller
lemma S1 : Y.S<1 := sub_pos.mp H.less
end Delta.Data.Good

end PL01.Family.TwoQuery.Slate
