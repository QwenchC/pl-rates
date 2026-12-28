import Papers.OasisCorrection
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

lemma offer : Y.row.q=Y.row.V^2/2+Y.row.z*Y.row.P12 := by
  rw [H.P12,H.entry_sq]
  change Y.e^3*(Y.e*Y.v2/2+Y.Z*Y.P12)=Y.e^4*Y.v2/2+Y.e^2*Y.Z*(Y.e*Y.P12)
  ring
lemma step : Y.row.a*(Y.row.d+Y.row.x)=Y.row.D0-Y.row.P10 := by
  rw [Chart.D0,H.entry_sq,H.P10]
  change Y.p/Y.e*(Y.e*Y.d/Y.p+Y.x)=(Y.R2-Y.e^4*Y.v2)/2-Y.e^2*Y.P10
  have hp := H.p
  have he := H.pos
  rw [Y.expose_d,Data.namedd,x_eq]
  field_simp
  ring
lemma contact : Y.row.Contact :=
  H.frame.contact_of H.leave (div_pos (mul_pos H.pos H.d) H.p) H.offer H.step H.P01 H.P02
lemma value :
    (Y.row.a+Y.row.R2)*Y.row.qU=(2*Y.row.q-Y.row.a*Y.row.C)*Y.row.inv := by
  change (Y.p/Y.e+Y.R2)*(Y.e^2*Y.qU)=
    (2*(Y.e^3*(Y.e*Y.v2/2+Y.Z*Y.P12))-Y.p/Y.e*(Y.e^2*Y.Z)^2)*(Y.iv/Y.e^2)
  have h := H.e2
  rw [Data.eq2] at h
  have he := H.pos
  field_simp
  linarith
lemma qrat : Y.row.Q=Y.e^4*Y.score := by
  rw [Chart.Q,Y.expose_score,Data.namedscore]
  change Y.e^2*Y.qU/(Y.iv/Y.e^2)=_
  have he := H.pos
  have hi := H.iv
  field_simp
end Upper.Data.Good

end PL01.Family.TwoQuery.Slate
