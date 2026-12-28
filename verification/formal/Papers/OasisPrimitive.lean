import Papers.OasisNu
import Papers.OasisPosition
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

lemma A : 0<Y.A := div_pos (mul_pos H.pos H.Z) H.W0
lemma G : 0<Y.G := div_pos H.pos (mul_pos H.B H.L1)
lemma a0_mu : Y.a0m0=Y.W0*((Y.c-Y.A+Y.A^3*head Y.A)-Y.H^3*Slate.tail Y.H) := by
  have hh := H.a0m0
  rw [m0_mu H.frame.pW] at hh
  have he := H.pos
  have hz := H.Z
  have hw := H.W0
  have ha : Y.row.W*(1/Y.row.z)=Y.A⁻¹ := by
    change Y.e*Y.W0*(1/(Y.e^2*Y.Z))=_
    rw [Data.A];field_simp
  have hb : Y.row.W*Y.row.s=Y.H := by
    change Y.e*Y.W0*(Y.e^2*Y.V)=_
    rw [Data.H];ring
  rw [ha,hb,mu_inv H.A H.hA,mu_tail H.hH] at hh
  apply mul_left_cancel₀ he.ne'
  rw [← hh,Data.c]
  exact mul_assoc .. 
lemma c1_mu : Y.c1m0=Y.B*((Y.c-Y.G+Y.G^3*head Y.G)-Y.J^3*Slate.tail Y.J) := by
  have hh := H.c1m0
  rw [m0_mu H.frame.base] at hh
  have he := H.pos
  have hb := H.B
  have hl := H.L1
  have ha : Y.row.b*Y.row.l=Y.G⁻¹ := by
    change Y.e*Y.B*(Y.L1/Y.e^2)=_
    rw [Data.G];field_simp
  have hk : Y.row.b*Y.row.β=Y.J := by
    change Y.e*Y.B*Y.K=_
    rw [Data.J];ring
  rw [ha,hk,mu_inv H.G H.hG,mu_tail H.hJ] at hh
  apply mul_left_cancel₀ he.ne'
  rw [← hh,Data.c]
  exact mul_assoc ..
lemma Wrelation : 1/Y.W0^2=1/Y.B^2+Y.e^2*Y.tau^2 := by
  have h := H.frame.east.frame
  rw [← H.wleft] at h
  change 1/(Y.e*Y.B)^2+Y.tau^2=1/(Y.e*Y.W0)^2 at h
  have he := H.pos
  have hb := H.B
  have hw := H.W0
  field_simp at h ⊢
  linarith
lemma Wdiff : Y.W0-Y.B= -(Y.e^2*(Y.B*(Y.tau*Y.W0))^2/(Y.B+Y.W0)) := by
  have h := H.Wrelation
  have hb := H.B
  have hw := H.W0
  field_simp at h ⊢
  linarith
end Upper.Data.Good

end PL01.Family.TwoQuery.Slate
