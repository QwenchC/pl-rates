import Papers.QuartzPosition
import Papers.QuartzLeading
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

lemma v2_pos : 0<Y.v2 := by
  have he := H.pos
  have hb := H.B
  have hz := H.Z
  have ht := mul_self_nonneg Y.tau
  rw [Arc.v2]
  positivity
lemma P1_pos : 0<Y.P1 := by
  have hb := H.B
  have he := H.pos
  have hl := H.L1
  rw [Arc.P1]
  positivity
lemma P1diff : Y.P1-Y.v2=Y.e^4*Y.v2*Y.P1*(Y.tau^2-(Y.e*Y.T)^2) := by
  have hg : 1/Y.v2-1/Y.P1=Y.e^4*(Y.tau^2-(Y.e*Y.T)^2) := by
    rw [Arc.P1,Arc.v2,one_div_one_div,one_div_one_div,← sq Y.L1,H.L1sq,← sq Y.Z]
    ring
  have hp := H.P1_pos
  have hv := H.v2_pos
  field_simp at hg
  linarith
lemma extra : Y.e*Y.a1m1/Y.Z=Y.e^2*Y.extra := by
  rw [Arc.extra,Arc.a1m1,H.P1diff];ring
lemma pa : Y.W0*(Y.A^3*Slate.head Y.A-Y.H^3*Slate.tail Y.H)=Y.e^2*Y.plusTerm := by
  have hw := H.W0
  rw [Arc.plusTerm,Arc.A,Arc.H];field_simp
lemma pb : Y.B*(Y.G^3*Slate.head Y.G-Y.J^3*Slate.tail Y.J)/(Y.Z*Y.L1)=Y.e^2*Y.endTerm := by
  have hl := H.L1
  have hb := H.B
  have hz := H.Z
  rw [Arc.endTerm,Arc.G,Arc.J];field_simp
lemma cancel (S : Y.Series) : Y.a0m0-Y.c1m0/(Y.Z*Y.L1)=Y.e^2*(Y.c*Y.lead-Y.tailTerm+Y.plusTerm-Y.endTerm) := by
  rw [H.a0_mu S,H.c1_mu S]
  linear_combination (norm:=ring) Y.c*H.leading-H.cancellation+H.pa-H.pb

lemma identity (S : Y.Series) :
    Y.row.P02-Y.row.P12=Y.e^3*Y.balance := by
  rw [Chart.P02,H.a0m0,H.c0m0,H.P12]
  have he := H.pos
  have hl := H.L0
  change Y.e*Y.a0m0+Y.e^2*Y.V/(Y.L0/Y.e)*Y.c0m0-Y.e*Y.P12=_
  rw [Arc.P12,show Y.e^2*Y.V/(Y.L0/Y.e)*Y.c0m0=Y.e^3*(Y.V*Y.c0m0/Y.L0) by field_simp,
    Y.balance_value]
  linear_combination (norm:=ring) Y.e*H.cancel S-Y.e*H.extra
lemma balanced (S : Y.Series) :
    Y.row.R2/2-(Y.row.r2/2-Y.row.J₂)-Y.row.F₂=Y.e^5*Y.Z*Y.balance := by
  rw [H.J₂,H.F₂,Chart.D0,Chart.D1]
  change _/2-(_/2-((_ - _)/2-Y.e^2*Y.Z*Y.row.P12))-
    ((_ - _)/2-Y.e^2*Y.Z*Y.row.P02)=_
  linear_combination (norm:=ring) Y.e^2*Y.Z*H.identity S
end Arc.Good

end PL01.Family.TwoQuery.Slate.Motion.High
