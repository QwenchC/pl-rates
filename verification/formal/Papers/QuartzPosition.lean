import Papers.QuartzMoments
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
lemma D1 : Y.row.D1=Y.e^2*Y.D := by
  rw [Chart.D1,H.entry_sq]
  change (Y.e^2*Y.r2-Y.e^4*Y.v2)/2=_
  rw [Arc.D];ring
lemma n : Y.row.n=Y.e^2*Y.n := by
  rw [Chart.n,H.a1m0,H.c1m0,Arc.n]
  have he := H.pos
  have hl := H.L1
  simp only [row]
  field_simp
lemma P10 : Y.row.P10=Y.e^2*Y.P10 := by
  rw [Chart.P10,H.D1,H.n,Arc.P10]
  simp only [row]
  have he := H.pos
  have hb := H.B
  rw [x_eq]
  field_simp
lemma P12 : Y.row.P12=Y.e*Y.P12 := by
  rw [Chart.P12,H.a1m1,H.c1m0,Arc.P12]
  simp only [row]
  have he := H.pos
  have hz := H.Z
  have hl := H.L1
  field_simp

lemma high_total :
    m₁ Y.row.W (1/Y.row.z) Y.row.s+m₁ 1 Y.row.L Y.row.α=Y.row.D0 := by
  rw [m₁,m₁,H.pair₀,H.first_sq,H.turn₀,end₀,Chart.D0,H.entry_sq]
  change _=(Y.R2-Y.e^4*Y.v2)/2;ring
lemma low_total :
    m₁ Y.row.w Y.row.τ Y.row.t+m₁ Y.row.b Y.row.l Y.row.β=Y.row.D1 := by
  rw [m₁,m₁,H.pair₁,H.second_sq,H.turn₁,H.end₁,H.D1,Arc.D];ring

lemma J₂ : Y.row.J₂=Y.row.D1-Y.row.z*Y.row.P12 := by
  have hz := H.ez
  have hl := H.el
  rw [Chart.J₂,j₂,Chart.Frame.gap_formula H.el,← H.low_total,Chart.P12]
  field_simp
  ring
lemma J₀ : Y.row.J₀=Y.row.D1-Y.row.P10 := by
  rw [Chart.J₀,j₀,sag_eq,Chart.Frame.gap_formula H.el,Chart.P10,Chart.n,← H.low_total]
  linear_combination (norm:=ring) (m₁ Y.row.w Y.row.τ Y.row.t+m₁ Y.row.b Y.row.l Y.row.β)*H.tau_rel
lemma F₂ : Y.row.F₂=Y.row.D0-Y.row.z*Y.row.P02 := by
  have hz := H.ez
  have hl := H.eL
  rw [Chart.F₂,Pattern.f₂,sag_eq,Chart.Frame.gap_formula hl,Chart.P02,← H.high_total]
  field_simp
  ring
end Arc.Good

end PL01.Family.TwoQuery.Slate.Motion.High
