import Papers.SpruceEnds
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Delta
namespace Data.Solved
variable {Z : Data} (H : Z.Solved)
include H
lemma duration : Z.row.duration=Z.e^2*Z.X*Z.o*Z.angle := by
  have hz : Pattern.angle Z.b Z.β Z.β=0 := by simp [Pattern.angle]
  simp only [Chart.duration,Data.row,zero_mul,zero_add,hz,H.area,mul_zero,add_zero]
  rw [Data.γ,Data.x]
  have ht := H.t
  field_simp
lemma price : Z.row.decay=Z.rate := by
  rw [Chart.decay,H.duration]
  change (1+Z.e^2)^2*(Z.e^2*Z.X*Z.o*Z.angle)/(Z.e^2*(Z.e^2+Z.R2)*Z.inv)=_
  have he := H.pos
  have hi : 0<Z.inv := H.root.inv_gt
  have hp := H.R_pos
  rw [Data.rate]
  change _=(Z.angle*(Z.o*(Z.X*((Z.e*Z.e+1)*(Z.e*Z.e+1)))))/
    ((Z.e*Z.e+Z.R2)*Z.inv)
  simp only [← sq]
  field_simp;ring
end Data.Solved

lemma gross (he : e∈Ioc (0:ℝ) mark) : (shape e).decay=readrate e := (solved he).price
end Delta

end PL01.Family.TwoQuery.Slate
