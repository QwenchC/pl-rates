import Papers.MapleEntry
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

def momentA (X : Chart) := m₀ X.w X.τ X.t+X.t/X.l*m₀ X.b X.l X.β
def momentB (X : Chart) := m₁ X.w X.τ X.t+m₁ X.b X.l X.β

variable {P : Node} {F : ℝ → Node}
namespace Along
variable (H : X.Root) (N : Along X F)
include H N

lemma dArc :
    HasDerivAt (fun t => sag ((F t).w X.z) (F t).τ (F t).t)
      (m₁ X.w X.τ X.t*rate F Node.τ+m₂ X.w X.τ X.t*swing F/2+
        (X.τ-X.t)*innerRate F X.z) 0 := by
  have hu := Variation.sag_slope (s:=0) (v₁:=fun u => (F u).w X.z)
    (f₁:=fun u => (F u).τ) (f₂:=fun u => (F u).t) (N.good H).w
    (N.dw H) (N.dτ H) N.dt (N.dWidth H) (N.dPair H)
  rwa [N.root,Seed.w H,Seed.τ H,Seed.t] at hu

lemma dSpan : HasDerivAt (fun t => m₁ (F t).b ((F t).l X.z) (F t).β)
    (endRate F-innerRate F X.z) 0 := by
  convert! ((N.dEnd H).sub (N.dJoint H)).div_const 2 using 1
  ring

lemma dRight : HasDerivAt (fun t => (F t).J₀ X.z)
    (-rate F Node.o*momentA X+momentB X*(rate F Node.o*X.τ+X.o*rate F Node.τ)+
      X.o*m₂ X.w X.τ X.t*swing F/2-X.o/X.l*m₀ X.b X.l X.β*rate F Node.t+
      X.o*X.τ*endRate F) 0 := by
  have hh := (N.dτ H).sub N.dt
  have hm := (N.dArc H).add (hh.mul (N.dSpan H))
  have hd := (N.do' H).mul (hm.add (N.dt.mul (N.dCost H)))
  convert! hd using 1
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,N.root,Seed.w H,Seed.τ H,Seed.t,Seed.b H,
    Seed.o H,Seed.l H,Seed.β,Seed.J₂ H]
  rw [momentA,momentB,Chart.J₂,j₂,Pattern.gap,sag_eq,sag_eq]
  have hl := H.last
  field_simp
  ring
end Along

end PL01.Family.TwoQuery.Slate.Motion
