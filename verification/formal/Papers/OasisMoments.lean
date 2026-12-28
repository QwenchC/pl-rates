import Papers.OasisRadii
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
lemma a0m0 : m₀ Y.row.W (1/Y.row.z) Y.row.s=Y.e*Y.a0m0 := by
  rw [m₀,H.a0A,H.pair₀,H.first_sq,Data.a0m0]
  simp only [row]
  have he := H.pos
  have hz := H.Z
  field_simp
  ring
lemma a0m1 : m₁ Y.row.W (1/Y.row.z) Y.row.s=Y.e^2*Y.a0m1 := by
  rw [m₁,H.pair₀,H.first_sq,Data.a0m1]
  ring
lemma a0m2 : m₂ Y.row.W (1/Y.row.z) Y.row.s=Y.e^3*Y.a0m2 := by
  rw [m₂,H.a0m0,H.a0A,Data.a0m2]
  simp only [row]
  ring
lemma a1m0 : m₀ Y.row.w Y.row.τ Y.row.t=Y.e^2*Y.a1m0 := by
  rw [m₀,a1A,H.pair₁,H.second_sq,Data.a1m0]
  simp only [row]
  ring
lemma a1m1 : m₁ Y.row.w Y.row.τ Y.row.t=Y.e^4*Y.a1m1 := by
  rw [m₁,H.pair₁,H.second_sq,Data.a1m1]
  ring
lemma a1m2 : m₂ Y.row.w Y.row.τ Y.row.t=Y.e^6*Y.a1m2 := by
  rw [m₂,H.a1m0,a1A,Data.a1m2]
  simp only [row]
  ring
lemma c0m0 : m₀ 1 Y.row.L Y.row.α=Y.c0m0 := by
  rw [m₀,H.c0A,H.end₀,H.turn₀,Data.c0m0]
  simp only [row]
  have he := H.pos
  have hz := H.Z
  field_simp
  ring
lemma c0m1 : m₁ 1 Y.row.L Y.row.α=Y.c0m1 := by
  rw [m₁,H.end₀,H.turn₀,Data.c0m1]
  ring
lemma c0m2 : m₂ 1 Y.row.L Y.row.α=Y.c0m2 := by
  rw [m₂,H.c0m0,H.c0A,Data.c0m2]

  ring
lemma c1m0 : m₀ Y.row.b Y.row.l Y.row.β=Y.e*Y.c1m0 := by
  rw [m₀,H.c1A,H.end₁,H.turn₁,Data.c1m0]
  simp only [row]
  have he := H.pos
  have hz := H.Z
  field_simp
  ring
lemma c1m1 : m₁ Y.row.b Y.row.l Y.row.β=Y.e^2*Y.c1m1 := by
  rw [m₁,H.end₁,H.turn₁,Data.c1m1]
  ring
lemma c1m2 : m₂ Y.row.b Y.row.l Y.row.β=Y.e^3*Y.c1m2 := by
  rw [m₂,H.c1m0,H.c1A,Data.c1m2]
  simp only [row]
  ring
end Upper.Data.Good

end PL01.Family.TwoQuery.Slate
