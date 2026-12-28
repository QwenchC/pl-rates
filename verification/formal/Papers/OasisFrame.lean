import Papers.OasisRow
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {x : ℝ} {v : ℝ → Point Upper.cfg} {Y : Upper.Data}
namespace Upper.Data.Good
variable (H : Y.Good)
include H

lemma o_rel : Y.row.o=Y.row.y/Y.row.b := by
  change Y.o=Y.e*Y.y/(Y.e*Y.B)
  have he := H.pos
  have hb := H.B
  rw [Data.y];field_simp
lemma k_rel : Y.row.x+Y.row.y*Y.row.k=1 := by
  change Y.x+Y.e*Y.y*(Y.k/Y.e)=1
  have he := H.pos
  have hy := H.y
  rw [Data.k];field_simp;ring
lemma tau_rel : Y.row.x/Y.row.B+Y.row.τ*Y.row.o=1 := by
  change Y.x/(Y.e*Y.B)^2+Y.tau*Y.o=1
  have he := H.pos
  have ho := H.o
  have hb := H.B
  rw [Data.tau,x_eq];field_simp;ring
lemma L0 : 0<Y.L0 := by
  have hk := H.k
  have he := H.pos
  have hv := H.V
  rw [Data.L0];positivity
lemma L1 : 0<Y.L1 := by
  have hz := H.Z
  have he := H.pos
  have hv := H.T
  rw [Data.L1];positivity
lemma W0 : 0<Y.W0 := by
  have hk := H.k
  have he := H.pos
  rw [Data.W0];positivity
lemma W1 : 0<Y.W1 := by
  have he := H.pos
  have hb := H.B
  have hz := H.Z
  rw [Data.W1];positivity
lemma L0sq : Y.L0^2=Y.k^2+Y.e^6*Y.V^2 := by
  have h := H.L0
  rw [Data.L0] at h ⊢
  rw [Real.sq_sqrt (Real.sqrt_pos.mp h).le]
  ring
lemma L1sq : Y.L1^2=1/Y.Z^2+Y.e^6*Y.T^2 := by
  have h := H.L1
  rw [Data.L1] at h ⊢
  rw [Real.sq_sqrt (Real.sqrt_pos.mp h).le]
  ring_nf
lemma W0sq : 1/Y.W0^2=Y.e^2+Y.k^2 := by
  have hk := H.k
  have he := H.pos
  rw [Data.W0,div_pow,one_pow,one_div_one_div,Real.sq_sqrt (by positivity)];ring
lemma W1sq : 1/Y.W1^2=1/Y.Z^2+(Y.e/Y.B)^2 := by
  have he := H.pos
  have hb := H.B
  have hz := H.Z
  rw [Data.W1,div_pow,one_pow,one_div_one_div,Real.sq_sqrt (by positivity),sq Y.Z,sq]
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
end Upper.Data.Good

end PL01.Family.TwoQuery.Slate
