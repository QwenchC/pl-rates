import Papers.QuartzRadii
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
lemma a0m0 : m₀ Y.row.W (1/Y.row.z) Y.row.s=Y.e*Y.a0m0 := by
  rw [m₀,H.a0A,H.pair₀,H.first_sq,Arc.a0m0]
  simp only [row]
  have he := H.pos
  have hz := H.Z
  field_simp
lemma a1m0 : m₀ Y.row.w Y.row.τ Y.row.t=Y.e^2*Y.a1m0 := by
  rw [m₀,a1A,H.pair₁,H.second_sq,Arc.a1m0]
  simp only [row]
  ring
lemma a1m1 : m₁ Y.row.w Y.row.τ Y.row.t=Y.e^4*Y.a1m1 := by
  rw [m₁,H.pair₁,H.second_sq,Arc.a1m1]
  ring
lemma c0m0 : m₀ 1 Y.row.L Y.row.α=Y.c0m0 := by
  rw [m₀,H.c0A,end₀,H.turn₀,Arc.c0m0]
  simp only [row]
  have he := H.pos
  have hz := H.Z
  field_simp
lemma c1m0 : m₀ Y.row.b Y.row.l Y.row.β=Y.e*Y.c1m0 := by
  rw [m₀,H.c1A,H.end₁,H.turn₁,Arc.c1m0]
  simp only [row]
  have he := H.pos
  have hz := H.Z
  field_simp
end Arc.Good

end PL01.Family.TwoQuery.Slate.Motion.High
