import Papers.MapleCancel
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
namespace Seed
variable (H : X.Root)
include H

lemma price_eq :
    -X.a*(X.d-X.x)+direct X=X.x*X.yy₀/X.y^2-Lyx X.g X.s X.L X.W X.α X.z := by
  have hx := H.xy
  unfold Chart.xy at hx
  rw [direct_eq H]
  have hy := H.side
  field_simp at hx ⊢
  linear_combination hx - X.x*H.yy
end Seed

namespace Along
variable {F : ℝ → Node}
variable (H : X.Root) (N : Along X F)
include H N

lemma worth : -X.a*rate F Node.B+inverseCost X*swing F=
    -X.yy₀/(2*X.y^2)*rate F Node.B := by
  rw [Seed.inverse_eq H]
  have he : -X.B^2*X.yy₁/(2*X.y^2)*swing F=X.yy₁*rate F Node.B/(2*X.y^2) := by
    rw [← neg_eq_iff_eq_neg.mpr (N.swing_eq H)]
    ring
  rw [he]
  have hy := H.side
  field_simp
  linear_combination rate F Node.B*H.yy

lemma price_rate (hj : X.j=0) :
    netRate X F= -rate F Node.y/X.y*X.yy₀-Lyx X.g X.s X.L X.W X.α X.z*rate F Node.x := by
  rw [N.reduced H hj,Seed.price_eq H,sub_eq_add_neg (_*rate F Node.x),add_assoc,← neg_mul X.a,N.worth H]
  have hy := H.side
  field_simp
  linear_combination X.yy₀*N.y_line H
end Along

end PL01.Family.TwoQuery.Slate.Motion
