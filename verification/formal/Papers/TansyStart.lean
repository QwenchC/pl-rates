import Papers.TansyOut
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Delta.Data.Solved
variable {Z : Data} (H : Z.Solved)
include H
lemma tail : Z.row.tailCoeff=Z.t*Z.e*(Z.m2/Z.B-Z.x*Z.m1/(Z.y*Z.b)) := by
  simp only [Chart.tailCoeff,Chart.pairCoeff,Data.row,H.m2,H.m1,m_one_same,same_m₀]
  ring
lemma separation : Z.row.separation=Z.sep := by
  rw [Chart.separation,H.tail]
  change Z.d-((Z.x*Z.o/Z.t)/Z.C*(Z.t*Z.e*(Z.m2/Z.B-Z.x*Z.m1/(Z.y*Z.b)))+
    0*Z.Kr/Z.z*Z.row.component)/(Z.e^2*Z.inv)=_
  rw [zero_mul,zero_div,zero_mul,add_zero]
  change _=Z.d-(Z.X*Z.o*(Z.m2/Z.B-Z.x*Z.m1/(Z.y*Z.b)))/(Z.C*Z.inv)
  have he := H.pos
  have ht := H.t
  have hb := H.B
  have hc := H.C
  have hy := H.y
  have hf := H.b
  have hi : 0<Z.inv := H.root.inv_gt
  rw [Data.x]
  field_simp
end Delta.Data.Solved
lemma Delta.step_negative (he : e∈Ioc (0:ℝ) mark) : (shape e).separation<0 := by
  rw [shape,(solved he).separation]
  have hn := order.right e (domain (Ioc_subset_Icc_self he)) he.1
  rw [Pi.neg_apply,neg_pos] at hn
  exact hn

end PL01.Family.TwoQuery.Slate
