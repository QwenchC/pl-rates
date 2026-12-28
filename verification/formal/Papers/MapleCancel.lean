import Papers.MapleProject
import Papers.MapleNet
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
namespace Along
variable {F : ℝ → Node}
variable (H : X.Root) (N : Along X F)
include H N

lemma single_term (hj : X.j=0) :
    -(1-X.x+X.x*X.o*X.τ)*endRate F+X.x*X.o/X.l*m₀ X.b X.l X.β*rate F Node.t=
      -X.γ*X.l*m₂ X.b X.l X.β*swing F/2 := by
  rw [Seed.fraction H,Seed.no_jump H hj,← Seed.gamma_eq H]
  have hh := N.transfer H
  have hl := H.last
  field_simp at hh ⊢
  linarith only [congrArg (fun r => X.γ*X.l*r) hh,
    congrArg (fun r => 2*X.γ*m₀ X.b X.l X.β*r) (N.l_line H)]

lemma reduced (hj : X.j=0) : netRate X F=
    (-X.a*(X.d-X.x)+direct X)*rate F Node.x-X.a*rate F Node.B+inverseCost X*swing F := by
  have he : rate F Node.o= -(X.x*rate F Node.x/(X.B*X.o)+X.x^2*swing F/(2*X.o)) := by
    have ho := H.front
    have hb := H.Bpos
    have hh := N.o_line H
    field_simp at hh ⊢
    linarith
  rw [netRate,JRate,N.tau_line H,he,direct,inverseCost]
  linear_combination (norm:=ring) N.single_term H hj
end Along

end PL01.Family.TwoQuery.Slate.Motion
