import Papers.QuartzRow
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
variable {Y : Arc}
namespace Arc.Good
variable (H : Y.Good)
include H

lemma o_rel : Y.row.o=Y.row.y/Y.row.b := by
  change Y.o=Y.e*Y.y/(Y.e*Y.B)
  have he := H.pos
  have hb := H.B
  rw [Arc.y];field_simp
lemma k_rel : Y.row.x+Y.row.y*Y.row.k=1 := by
  change Y.x+Y.e*Y.y*(Y.k/Y.e)=1
  have he := H.pos
  have hy := H.y
  rw [Arc.k];field_simp;ring
lemma tau_rel : Y.row.x/Y.row.B+Y.row.τ*Y.row.o=1 := by
  change Y.x/(Y.e*Y.B)^2+Y.tau*Y.o=1
  have he := H.pos
  have ho := H.o
  have hb := H.B
  rw [Arc.tau,x_eq];field_simp;ring
lemma L0 : 0<Y.L0 := by
  have hk := H.k
  have he := H.pos
  have hv := H.V
  rw [Arc.L0];positivity
lemma L1 : 0<Y.L1 := by
  have hz := H.Z
  have he := H.pos
  have hv := mul_self_nonneg Y.T
  rw [Arc.L1];positivity
lemma W0 : 0<Y.W0 := by
  have hk := H.k
  have he := H.pos
  rw [Arc.W0];positivity
lemma W1 : 0<Y.W1 := by
  have he := H.pos
  have hb := H.B
  have hz := H.Z
  rw [Arc.W1];positivity
lemma L0sq : Y.L0^2=Y.k^2+Y.e^6*Y.V^2 := by
  have h := H.L0
  rw [Arc.L0] at h ⊢
  rw [Real.sq_sqrt (Real.sqrt_pos.mp h).le]
  ring
lemma L1sq : Y.L1^2=1/Y.Z^2+Y.e^6*Y.T^2 := by
  have h := H.L1
  rw [Arc.L1] at h ⊢
  rw [Real.sq_sqrt (Real.sqrt_pos.mp h).le]
  ring_nf
lemma W0sq : 1/Y.W0^2=Y.e^2+Y.k^2 := by
  have hk := H.k
  have he := H.pos
  rw [Arc.W0,div_pow,one_pow,one_div_one_div,Real.sq_sqrt (by positivity)];ring
lemma W1sq : 1/Y.W1^2=1/Y.Z^2+(Y.e/Y.B)^2 := by
  have he := H.pos
  have hb := H.B
  have hz := H.Z
  rw [Arc.W1,div_pow,one_pow,one_div_one_div,Real.sq_sqrt (by positivity),sq Y.Z,sq]
lemma wleft : 1/Y.row.W^2=1+Y.row.k^2 := by
  change 1/(Y.e*Y.W0)^2=1+(Y.k/Y.e)^2
  have he := H.pos
  rw [mul_pow,show 1/(Y.e^2*Y.W0^2)=(1/Y.W0^2)/Y.e^2 by ring,H.W0sq]
  field_simp
lemma wright : 1/Y.row.w^2=1/Y.row.B+1/Y.row.C := by
  change 1/(Y.e^2*Y.W1)^2=1/(Y.e*Y.B)^2+1/(Y.e^2*Y.Z)^2
  have he := H.pos
  have hb := H.B
  have hz := H.Z
  rw [mul_pow,show 1/((Y.e^2)^2*Y.W1^2)=(1/Y.W1^2)/(Y.e^2)^2 by ring,H.W1sq]
  field_simp
  ring

lemma ea : 0<Y.row.a := div_pos H.p H.pos
lemma eb : 0<Y.row.b := mul_pos H.pos H.B
lemma ez : 0<Y.row.z := mul_pos (sq_pos_of_pos H.pos) H.Z
lemma ey : 0<Y.row.y := mul_pos H.pos H.y
lemma el : 0<Y.row.l := div_pos H.L1 (sq_pos_of_pos H.pos)
lemma t_sq : Y.row.l^2=Y.row.t^2+1/Y.row.C := by
  change (Y.L1/Y.e^2)^2=(Y.e*Y.T)^2+1/(Y.e^2*Y.Z)^2
  have he := H.pos
  have hb := H.B
  have hz := H.Z
  rw [div_pow,H.L1sq]
  field_simp
  ring

lemma ek : 0<Y.row.k := div_pos H.k H.pos
lemma eL : 0<Y.row.L := div_pos H.L0 H.pos
lemma pw : 0<Y.row.w := mul_pos (sq_pos_of_pos H.pos) H.W1
lemma pW : 0<Y.row.W := mul_pos H.pos H.W0
lemma radial : Y.row.L^2=Y.row.k^2+Y.row.s^2 := by
  have he := H.pos
  change (Y.L0/Y.e)^2=(Y.k/Y.e)^2+(Y.e^2*Y.V)^2
  rw [div_pow,H.L0sq];field_simp
end Arc.Good

end PL01.Family.TwoQuery.Slate.Motion.High
