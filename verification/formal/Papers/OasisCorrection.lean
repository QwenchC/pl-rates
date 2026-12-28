import Papers.OasisLeading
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

lemma v2_pos : 0<Y.v2 := by
  have he := H.pos
  have hb := H.B
  have hz := H.Z
  have ht := H.tau
  rw [Data.v2]
  positivity
lemma P1_pos : 0<Y.P1 := by
  have hb := H.B
  have he := H.pos
  have hl := H.L1
  rw [Data.P1]
  positivity
lemma P1diff : Y.P1-Y.v2=Y.e^4*Y.v2*Y.P1*(Y.tau^2-(Y.e*Y.T)^2) := by
  have hg : 1/Y.v2-1/Y.P1=Y.e^4*(Y.tau^2-(Y.e*Y.T)^2) := by
    rw [Data.P1,Data.v2,one_div_one_div,one_div_one_div,← sq Y.L1,H.L1sq,← sq Y.Z]
    ring
  have hp := H.P1_pos
  have hv := H.v2_pos
  field_simp at hg
  linarith
lemma extra : Y.e*Y.a1m1/Y.Z=Y.e^2*Y.extra := by
  rw [Data.extra,Data.a1m1,H.P1diff];ring
lemma pa : Y.W0*(Y.A^3*head Y.A-Y.H^3*Slate.tail Y.H)=Y.e^2*Y.plusTerm := by
  have hw := H.W0
  rw [Data.plusTerm,Data.A,Data.H];field_simp
lemma pb : Y.B*(Y.G^3*head Y.G-Y.J^3*Slate.tail Y.J)/(Y.Z*Y.L1)=Y.e^2*Y.endTerm := by
  have hl := H.L1
  have hb := H.B
  have hz := H.Z
  rw [Data.endTerm,Data.G,Data.J];field_simp
lemma cancel : Y.a0m0-Y.c1m0/(Y.Z*Y.L1)=Y.e^2*(Y.c*Y.lead-Y.tailTerm+Y.plusTerm-Y.endTerm) := by
  rw [H.a0_mu,H.c1_mu]
  linear_combination (norm:=ring) Y.c*H.leading-H.cancellation+H.pa-H.pb
lemma P02 : Y.row.P02=Y.row.P12 := by
  rw [Chart.P02,H.a0m0,H.c0m0,H.P12]
  have he := H.pos
  have hl := H.L0
  change Y.e*Y.a0m0+Y.e^2*Y.V/(Y.L0/Y.e)*Y.c0m0=_
  rw [Data.P12,show Y.e^2*Y.V/(Y.L0/Y.e)*Y.c0m0=Y.e^3*(Y.V*Y.c0m0/Y.L0) by field_simp]
  have h := H.e1
  rw [Y.eq1_value] at h
  linear_combination (norm:=ring) Y.e*H.cancel-Y.e*H.extra+Y.e^3*h
end Upper.Data.Good

end PL01.Family.TwoQuery.Slate
