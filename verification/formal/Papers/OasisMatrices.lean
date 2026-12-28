import Papers.OasisMoments
import Papers.OasisVectors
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

lemma westYY : Y.row.yy₀=Y.e*Y.J11 := by
  rw [Chart.yy₀,Lyy,H.a0m2,H.c0m0,Data.J11]
  simp only [row]
  have he := H.pos
  have hl := H.L0
  field_simp
lemma westZZ : Y.row.zz₀=Y.e*Y.J22 := by
  rw [Chart.zz₀,Lzz,H.a0m0,H.c0m0,Data.J22]
  simp only [row]
  have he := H.pos
  have hl := H.L0
  field_simp
lemma eastYY : Y.row.yy₁=Y.e*Y.H11 := by
  rw [Chart.yy₁,Ryy,quad,quad,H.a1m0,H.a1m1,H.a1m2,H.c1m0,H.c1m1,H.c1m2,
    Data.H11,Data.z1]
  simp only [row]
  rw [x_eq]
  have he := H.pos
  have hl := H.L1
  have hb := H.B
  field_simp
  ring
lemma eastZZ : Y.row.zz₁=Y.e*Y.H22 := by
  rw [Chart.zz₁,Rzz,H.a1m2,H.c1m0,Data.H22]
  simp only [row,zero_mul,mul_zero,add_zero,zero_add]
  have he := H.pos
  have hl := H.L1
  have hz := H.Z
  field_simp
lemma yy : Y.row.yy₀+Y.row.yy₁=2*Y.row.a*Y.row.y^2 := by
  have h := H.e3
  rw [Data.eq3] at h
  rw [H.westYY,H.eastYY]
  change Y.e*Y.J11+Y.e*Y.H11=2*(Y.p/Y.e)*(Y.e*Y.y)^2
  have he := H.pos
  field_simp
  linarith
lemma zz : Y.row.zz₀+Y.row.zz₁=Y.row.a*Y.row.C*Y.row.inv := by
  have h := H.e4
  rw [Data.eq4] at h
  rw [H.westZZ,H.eastZZ]
  change Y.e*Y.J22+Y.e*Y.H22=Y.p/Y.e*(Y.e^2*Y.Z)^2*(Y.iv/Y.e^2)
  have he := H.pos
  field_simp
  linarith
end Upper.Data.Good

end PL01.Family.TwoQuery.Slate
