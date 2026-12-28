import Papers.QuartzPoint
import Papers.QuartzAngles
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

lemma second_sq : Pattern.reach Y.row.w Y.row.τ^2=Y.e^4*Y.v2 := by
  rw [reach_sq H.pw]
  change 1/(1/(Y.e^2*Y.W1)^2+Y.tau^2)=_
  rw [mul_pow,show 1/((Y.e^2)^2*Y.W1^2)=(1/Y.W1^2)/Y.e^4 by ring,
    H.W1sq,Arc.v2]
  have he := H.pos
  have hb := H.B
  have hz := H.Z
  field_simp
lemma first_sq : Pattern.reach Y.row.W (1/Y.row.z)^2=Y.e^4*Y.v2 := by
  rw [← H.second_sq,reach_sq H.pW,reach_sq H.pw,H.wleft,H.wright,← H.frame]
  change 1/(1/Y.row.b^2+Y.row.τ^2+(1/Y.row.z)^2)=
    1/(1/Y.row.b^2+1/Y.row.z^2+Y.row.τ^2)
  ring
lemma entry_sq : Y.row.V^2=Y.e^4*Y.v2 := H.first_sq
lemma turn₀ : Pattern.reach 1 Y.row.L^2=Y.e^2*Y.P0 := by
  rw [reach_sq one_pos]
  change 1/(1/1^2+(Y.L0/Y.e)^2)=_
  have he := H.pos
  have hl := H.L0
  rw [Arc.P0];field_simp
lemma turn₁ : Pattern.reach Y.row.b Y.row.l^2=Y.e^4*Y.P1 := by
  rw [reach_sq H.eb]
  change 1/(1/(Y.e*Y.B)^2+(Y.L1/Y.e^2)^2)=_
  have he := H.pos
  have hb := H.B
  have hl := H.L1
  rw [Arc.P1];field_simp
lemma pair₀ : Pattern.reach Y.row.W Y.row.s^2=Y.e^2*Y.P0 := by
  rw [← H.turn₀,reach_sq H.pW,reach_sq one_pos,H.wleft,H.radial]
  ring
lemma pair₁ : Pattern.reach Y.row.w Y.row.t^2=Y.e^4*Y.P1 := by
  rw [← H.turn₁,reach_sq H.pw,reach_sq H.eb,H.wright,H.t_sq]
  change 1/(1/Y.row.b^2+1/Y.row.C+Y.row.t^2)=_
  ring
omit H in
lemma end₀ : Pattern.reach 1 Y.row.α^2=Y.R2 := by
  rw [reach_sq one_pos,Arc.R2,one_pow,div_one,sq];rfl
lemma end₁ : Pattern.reach Y.row.b Y.row.β^2=Y.e^2*Y.r2 := by
  rw [reach_sq H.eb]
  change 1/(1/(Y.e*Y.B)^2+Y.K^2)=Y.e^2*Y.r2
  have he := H.pos
  have hb := H.B
  have hk := H.K
  rw [Arc.r2];field_simp
end Arc.Good

end PL01.Family.TwoQuery.Slate.Motion.High
