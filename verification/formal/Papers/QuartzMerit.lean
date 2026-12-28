import Papers.QuartzRebate
import Papers.QuartzBalance
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Arc
variable (Y : Arc)
def energy := Y.row.S-(Y.row.S-Y.row.x+Y.row.J₀/Y.row.a)*Y.row.x-Y.row.B-
  Y.row.F₀/Y.row.a
def common := (-(Y.e*Y.B)^2)-Y.e^2*Y.r2/(2*(Y.p/Y.e))+Y.e^2*Y.B*Y.fixed/Y.p
end Arc

variable {Y : Arc}
namespace Arc.Good
variable (H : Y.Good)
include H

lemma S_eq : Y.row.S=(Y.row.R2-Y.row.r2)/(2*Y.row.a) := by
  change Y.e*(Y.R2-Y.e^2*Y.r2)/(2*Y.p)=(Y.R2-Y.e^2*Y.r2)/(2*(Y.p/Y.e))
  have he := H.pos
  have hp := H.p
  field_simp
lemma expand : Y.energy =
    Y.row.x^2-Y.row.B-Y.row.r2/(2*Y.row.a)+
    (1-Y.row.x)/Y.row.a*(Y.row.R2/2-Pattern.gap 1 Y.row.L Y.row.α)+
    Y.row.x/Y.row.a*(Y.row.V^2/2+Y.row.P10) := by
  have ha := H.ea
  rw [Arc.energy,H.S_eq,H.J₀,Chart.F₀,Chart.D1,Pattern.f₀]
  field_simp
  ring
lemma portion (S : Y.Small) :
    (1-Y.row.x)/Y.row.a*(Y.row.R2/2-Pattern.gap 1 Y.row.L Y.row.α)=
    Y.e^2*Y.B*Y.fixed/Y.p+Y.e^4*(Y.f*Y.fixed-
      Y.F*Y.h*(1-Y.stride*Y.stride*realPhi 1 (Y.stride*Y.stride))*(1/2))/Y.p := by
  have he := H.pos
  have hp := H.p
  have hl := H.L0
  rw [H.rebate S,stride_term S]
  have hh : (1-Y.row.x)/Y.row.a/Y.row.L=Y.e^2*Y.F/Y.p := by
    change (1-Y.x)/(Y.p/Y.e)/(Y.L0/Y.e)=_
    rw [Arc.F];field_simp
  rw [← mul_div_assoc, mul_div_right_comm,hh]
  linear_combination (norm:=ring) Y.e^2*Y.fixed/Y.p*H.rationalized

theorem energy_eq (S : Y.Small) : Y.energy=Y.common+Y.e^4*Y.merit := by
  rw [H.expand,H.portion S,H.entry_sq,H.P10,Arc.common,Arc.merit]
  change Y.x^2-(Y.e*Y.B)^2-Y.e^2*Y.r2/(2*(Y.p/Y.e))+
    _+Y.x/(Y.p/Y.e)*(Y.e^4*Y.v2/2+Y.e^2*Y.P10)=_
  rw [x_eq,show 1-Y.e=Y.p from rfl]
  have hp := H.p
  have he := H.pos
  field_simp
  ring
end Arc.Good

end PL01.Family.TwoQuery.Slate.Motion.High
