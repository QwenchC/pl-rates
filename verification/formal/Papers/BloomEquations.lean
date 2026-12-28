import Papers.BloomSlice
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Upper.Jacobian
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

namespace Values
open Data
variable {Z : Data} (h : Values Z)
include h
lemma r0 : Z.res0=Z.c-Z.B := by
  have hb := h.B
  rw [Z.expose_eq0,eq0,h.c0,h.k_eq,h.L0_eq,h.e,h.p_eq,h.y_eq]
  simp [hb.ne']

lemma r1 : Z.res1=Z.c*(Z.V*Z.B-Z.B^3/2) := by
  have hb := h.B
  have ht : Z.tau=1 := by simp [Data.tau,h.e,h.o_eq]
  rw [Z.expose_eq1,Z.eq1_value,Data.lead,Data.extra,Data.tailTerm,Data.plusTerm,
    Data.endTerm,h.W0_eq,ht,h.c0,h.L0_eq,h.e]
  norm_num
  field_simp
  ring

lemma r2 : Z.res2=Z.B*Z.U-(2*Z.c*Z.B-Z.Z)/Z.K := by
  have hz := h.Zpos
  have hb := h.B
  have hk := h.K
  rw [Z.expose_eq2,eq2,Data.P12,h.c1,h.iv_eq,h.p_eq,h.e,Data.qU,
    h.L0_eq,h.k_eq,h.y_eq,h.L1_eq]
  simp only [zero_mul,mul_one,zero_add,zero_div]
  field_simp

lemma r3 : Z.res3=Z.c*Z.B+Z.c*Z.B/Z.K-2*Z.B^2 := by
  have hb := h.B
  have hh : Z.J11=Z.c*Z.B := by
    rw [Data.J11,h.g_eq,h.k_eq,h.L0_eq,h.c0,h.e]
    field_simp
    ring
  rw [Z.expose_eq3,eq3,hh,h.H11_eq,h.y_eq,h.p_eq]
  ring

lemma r4 : Z.res4=(Z.c*Z.B-Z.Z)/Z.K := by
  have hz := h.Zpos
  have hk := h.K
  have hh : Z.H22=Z.c*Z.B/Z.K := by
    rw [Data.H22,h.gam_eq,h.c1,h.L1_eq,h.e]
    simp only [zero_mul,mul_zero,zero_add,add_zero]
    field_simp
  rw [Z.expose_eq4,eq4,Data.J22,hh,h.iv_eq,h.p_eq,h.e]
  simp only [zero_add,mul_zero,mul_one,zero_div]
  field_simp

lemma r5 : Z.res5=Z.X*Z.c/(Z.K*Z.B)-Z.B^2/2 := by
  have hb := h.B
  have hk := h.K
  have hh : Z.P10=0 := by simp [Data.P10,Data.n,Data.a1m0,Data.a1A,h.e]
  have hp : Z.P0=Z.B^2 := by simp [Data.P0,h.e,h.L0_eq,sq]
  rw [Z.expose_eq5,eq5,hh,Data.a0m1,hp,h.H11_eq,h.y_eq,h.e]
  simp only [zero_add,zero_mul,mul_zero,add_zero,sub_zero,zero_div]
  field_simp
  ring
end Values

end PL01.Family.TwoQuery.Slate.Upper.Jacobian
