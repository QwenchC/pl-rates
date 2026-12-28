import Papers.QuartzPrimitive
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
namespace Arc
variable (Y : Arc)
def lead := -(Y.B*(Y.tau*Y.W0))^2/(Y.B+Y.W0)+Y.e^4*Y.B*(Y.Z*Y.T)^2/
  ((Y.Z*Y.L1)*(1+Y.Z*Y.L1))
def plusTerm := Y.e*Y.Z^3*Slate.head Y.A/Y.W0^2-Y.e^7*Y.W0*(Y.V*Y.W0)^3*Slate.tail Y.H
def endTerm := Y.e*Y.B/(Y.Z*Y.L1)*
    ((1/(Y.B*Y.L1))^3*Slate.head Y.G-(Y.B*Y.K)^3*Slate.tail Y.J)
def extra := Y.e^3*Y.v2*Y.P1*(Y.tau^2-(Y.e*Y.T)^2)/(2*Y.Z)
def tailTerm := Y.e^5*Y.Z*(Y.T/Y.L1)^2
lemma balance_value : Y.balance=Y.c*Y.lead+Y.V*Y.c0m0/Y.L0-Y.extra-Y.tailTerm+
    Y.plusTerm-Y.endTerm := by
  simp only [Arc.balance,lead,plusTerm,endTerm,extra,tailTerm,Slate.head,Slate.tail,← sq]
  ring
end Arc
variable {Y : Arc}
namespace Arc.Good
variable (H : Y.Good)
include H

lemma normOne : (Y.Z*Y.L1)^2=1+Y.e^6*(Y.Z*Y.T)^2 := by
  have hz := H.Z
  rw [mul_pow,H.L1sq]
  field_simp
lemma shiftB : Y.B-Y.B/(Y.Z*Y.L1)=Y.e^6*Y.B*(Y.Z*Y.T)^2/
    ((Y.Z*Y.L1)*(1+Y.Z*Y.L1)) := by
  have hl := H.L1
  have hz := H.Z
  have hb := H.B
  field_simp
  linarith [H.normOne]
lemma leading : Y.W0-Y.B/(Y.Z*Y.L1)=Y.e^2*Y.lead := by
  rw [Arc.lead]
  linear_combination (norm:=ring) H.Wdiff+H.shiftB
lemma cancellation : Y.W0*Y.A-Y.B*Y.G/(Y.Z*Y.L1)=Y.e^2*Y.tailTerm := by
  have he := H.pos
  have hl := H.L1
  have hz := H.Z
  have hb := H.B
  have hw := H.W0
  rw [Arc.A,Arc.G,Arc.tailTerm]
  field_simp
  linarith [H.normOne]
end Arc.Good

end PL01.Family.TwoQuery.Slate.Motion.High
