import Papers.TansyOut
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Chart
def edge (Z : Chart) :=
  m₁ Z.w Z.τ Z.t/Z.B-Z.x/(Z.b*Z.y)*m₀ Z.w Z.τ Z.t-Z.t*Z.pairCoeff
lemma split_cost (Z : Chart) : Z.component-Z.tailCoeff=Z.edge := by
  rw [component,tailCoeff,edge,Chart.n]
  ring

namespace Root
variable (H : X.Root)
include H
lemma first_only (hj : X.j=0) :
    X.a*X.separation=X.a*X.d-X.component+X.γ/(X.C*X.inv)*X.edge := by
  have hi := H.inv_gt
  have ha := H.pos
  have hn : X.g*X.s/X.z=X.inv-X.γ/X.C := by linarith [H.norm]
  rw [separation,hn,← split_cost]
  have hc := H.Cpos
  field_simp
  ring
lemma pitch : X.component=X.D1/X.B-X.x/(X.b*X.y)*X.n := by
  rw [component,H.outer_one]
lemma first_cost (hj : X.j=0) :
    X.a*X.separation=(X.R2-X.r2/X.B)/2+(1/X.B-1)*X.V^2/2-X.a*X.x-
      X.x/X.B*X.D1+(-X.o+X.x/(X.b*X.y))*X.n+X.γ/(X.C*X.inv)*X.edge := by
  rw [H.first_only hj,H.pitch,H.step,H.J₀_eq,Chart.P10,Chart.D1]
  have ha := H.pos
  rw [show X.S=(X.R2-X.r2)/(2*X.a) by
    rw [H.total,add_sub_cancel_left,mul_div_cancel_left₀ _ (mul_pos two_pos ha).ne']]
  have hb := H.Bpos
  field_simp
  ring
end Root
end Chart

end PL01.Family.TwoQuery.Slate
