import Papers.TansyEdge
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

lemma separation : Z.row.a*Z.row.separation=Z.e^2*Z.sep := by
  rw [H.root.first_cost rfl,H.excess,H.ratio_fee,H.n,H.D1,H.entry_sq]
  change (Z.R2-Z.e^2*Z.r2/(Z.e*Z.B)^2)/2+
    (1/(Z.e*Z.B)^2-1)*(Z.e^4*Z.v2)/2-Z.p/Z.e*Z.x-Z.x/(Z.e*Z.B)^2*(Z.e^2*Z.D)+
    (-Z.o+Z.x/(Z.e*Z.B*(Z.e*Z.y)))*(Z.e^2*Z.n)+
    Z.gam/(Z.Z^2*Z.iv)*(Z.e^2*Z.excess)=_
  rw [H.r_split,H.tilt,x_eq,Z.expose_sep,Data.namedsep]
  have he := H.pos
  have hb := H.B
  have ho := H.o
  have hz := H.Z
  have hi : 0<Z.iv := by
    have hm : 0<Z.iv/Z.e^2 := H.root.inv_gt
    simpa using (lt_div_iff₀ (sq_pos_of_pos he)).mp hm
  field_simp
  ring
end Upper.Data.Good

end PL01.Family.TwoQuery.Slate
