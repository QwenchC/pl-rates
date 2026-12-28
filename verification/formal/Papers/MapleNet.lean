import Papers.MaplePrice
import Papers.MapleLinear
import Papers.MapleContacts
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

def JRate (X : Chart) (F : ℝ → Node) :=
  -rate F Node.o*momentA X+momentB X*(rate F Node.o*X.τ+X.o*rate F Node.τ)+
  X.o*m₂ X.w X.τ X.t*swing F/2-X.o/X.l*m₀ X.b X.l X.β*rate F Node.t+
  X.o*X.τ*endRate F
def netRate (X : Chart) (F : ℝ → Node) :=
  -(1-X.x)*endRate F-X.a*(X.d-X.x)*rate F Node.x-X.a*rate F Node.B-X.x*JRate X F

namespace Along
variable {F : ℝ → Node}
variable (H : X.Root) (N : Along X F)
include H N

lemma dS : HasDerivAt (fun t => (F t).S X) (-endRate F/X.a) 0 := by
  convert! ((N.dr H).const_sub X.R2).div_const (2*X.a) using 1
  ring
lemma dStep : HasDerivAt (fun t => (F t).d X)
    (-endRate F/X.a-rate F Node.x+JRate X F/X.a) 0 :=
  ((N.dS H).sub N.dx).add ((N.dRight H).div_const X.a)
lemma dNet :
    HasDerivAt (fun t => (F t).net X) (netRate X F) 0 := by
  have hp := (((N.dS H).sub ((N.dStep H).mul N.dx)).sub N.dB).const_mul X.a
  convert! hp using 1
  rw [N.root,Seed.x,Seed.d H,netRate]
  have ha := H.pos
  field_simp
  ring
end Along

end PL01.Family.TwoQuery.Slate.Motion
