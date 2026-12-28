import Papers.TansySplit
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}
namespace Upper.Data.Good
variable {Z : Data} (H : Z.Good)
include H

lemma excess : Z.row.edge=Z.e^2*Z.excess := by
  rw [Chart.edge,Chart.pairCoeff,H.a1m0,H.a1m1,H.a1m2]
  have he := H.pos
  have hb := H.B
  have hy := H.y
  simp only [Data.row,Data.excess,x_eq]
  field_simp
lemma r_split : Z.R2-Z.e^2*Z.r2/(Z.e*Z.B)^2=
    Z.e^2*(Z.r2*Z.R2*((Z.B*Z.K)^2-Z.U^2)/Z.B^2) := by
  have he := H.pos
  have hb := H.B
  have hu := H.U
  have hk := H.K
  rw [Data.r2,Data.R2]
  field_simp
  ring
lemma tilt : -Z.o+Z.x/(Z.e*Z.B*(Z.e*Z.y))=
    (Z.e*Z.X/Z.B^2+Z.e^4*(Z.X/Z.B)^2-1)/Z.o := by
  have he := H.pos
  have hb := H.B
  have ho := H.o
  have hm := H.o_sq
  rw [Data.y,x_eq]
  field_simp
  field_simp at hm
  linarith
lemma ratio_fee : Z.row.γ/(Z.row.C*Z.row.inv)=Z.gam/(Z.Z^2*Z.iv) := by
  have he := H.pos
  have hi := H.Z
  have hm : 0<Z.iv := by
    have hi : 0<Z.iv/Z.e^2 := H.root.inv_gt
    simpa using (lt_div_iff₀ (sq_pos_of_pos he)).mp hi
  simp only [Data.row];field_simp
end Upper.Data.Good

end PL01.Family.TwoQuery.Slate
