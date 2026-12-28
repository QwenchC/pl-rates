import Papers.MaplePrice
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

def direct (X : Chart) := X.x/X.B*momentB X-X.x^2/(X.B*X.o)*momentA X
def inverseCost (X : Chart) :=
  X.x^2*momentB X-X.x^3/(2*X.o)*momentA X-X.x*X.o*m₂ X.w X.τ X.t/2-
  X.γ*X.l*m₂ X.b X.l X.β/2

namespace Seed
variable (H : X.Root)
include H

lemma direct_eq :
    direct X=X.x*Ry X.x X.y X.b X.w X.t X.τ X.l X.β/X.y := by
  rw [direct,momentA,momentB,Ry,H.orient,← H.b2]
  have hb := H.base
  have hy := H.side
  field_simp
lemma inverse_eq : inverseCost X= -X.B^2*X.yy₁/(2*X.y^2) := by
  rw [inverseCost,momentA,momentB,Chart.yy₁,Ryy,quad,quad,H.second,H.orient,← H.b2]
  have hb := H.base
  have hy := H.side
  have hl := H.last
  have ht := H.tap
  field_simp
  ring
lemma norm_o : X.o^2=1-X.x^2/X.B := by
  have hb := H.Bpos
  rw [H.orient,div_pow,H.b2]
  field_simp
  linarith [H.ellipse]
lemma fraction : 1-X.x+X.x*X.o*X.τ=X.o^2 := by
  rw [norm_o H]
  linear_combination (norm:=ring) X.x*H.angle
lemma no_jump (hj : X.j=0) : X.o^2=X.γ*X.l*X.β := by
  linarith [H.level]
lemma gamma_eq : X.γ*X.t=X.x*X.o := by rw [H.second,div_mul_cancel₀ _ H.tap.ne']
end Seed

end PL01.Family.TwoQuery.Slate.Motion
