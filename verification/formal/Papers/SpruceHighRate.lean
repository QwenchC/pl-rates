import Papers.SpruceEnds
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Upper
def grossRate (w : ℝ) := w^3*(atE path w).rate

namespace Data.Good
variable {Z : Data} (H : Z.Good)
include H
lemma duration : Z.row.duration=Z.e*Z.integral := by
  rw [Chart.duration,H.a0A,H.c0A,a1A,H.c1A,Data.integral]
  simp only [Data.row]
  have he := H.pos
  field_simp
lemma price : Z.row.decay=Z.e^3*Z.rate := by
  rw [Chart.decay,H.duration,Z.expose_rate,Data.namedrate]
  change (1+Z.p/Z.e)^2*(Z.e*Z.integral)/(Z.p/Z.e*(Z.p/Z.e+Z.R2)*(Z.iv/Z.e^2))=_
  have he := H.pos
  have hp := H.p
  have hv : 0<Z.iv := by
    have hi : 0<Z.iv/Z.e^2 := H.root.inv_gt
    simpa using (lt_div_iff₀ (sq_pos_of_pos he)).mp hi
  have hr : 0<Z.R2 := (sq_pos_of_pos (reach_pos one_pos _)).trans_eq H.frame.Rsq
  rw [show 1+Z.p/Z.e=1/Z.e by rw [Data.p];field_simp;ring,
    show Z.p/Z.e+Z.R2=(Z.e*Z.R2+Z.p)/Z.e by field_simp;ring]
  field_simp
end Data.Good

lemma gross (hw : w∈Ioc (0:ℝ) (1/2)) : (shape w).decay=grossRate w := (good hw).price
end Upper

end PL01.Family.TwoQuery.Slate
