import Papers.QuartzTerms
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

namespace Arc
variable (Y : Arc)
def p := 1-Y.e
def row : Chart where
  a := Y.p/Y.e
  x := Y.x
  B := (Y.e*Y.B)^2
  C := (Y.e^2*Y.Z)^2
  b := Y.e*Y.B
  z := Y.e^2*Y.Z
  y := Y.e*Y.y
  k := Y.k/Y.e
  o := Y.o
  τ := Y.tau
  W := Y.e*Y.W0
  w := Y.e^2*Y.W1
  α := Y.e*Y.U
  β := Y.K
  t := Y.e*Y.T
  s := Y.e^2*Y.V
  L := Y.L0/Y.e
  l := Y.L1/Y.e^2
  r2 := Y.e^2*Y.r2
  R2 := Y.R2
  S := Y.e*(Y.R2-Y.e^2*Y.r2)/(2*Y.p)
  γ := Y.x*Y.o/(Y.e*Y.T)
  g := Y.e^2*(Y.y/Y.k)
  j := 0
  d := ((Y.R2-Y.e^4*Y.v2)/2-Y.e^2*Y.P10)/(Y.p/Y.e)-Y.x
  q := Y.e^3*(Y.e*Y.v2/2+Y.Z*Y.P12)
  inv := Y.e^2*(Y.y/Y.k)*Y.V/Y.Z+Y.x*Y.o/(Y.e*Y.T)/(Y.e^2*Y.Z)^2
  qU := Y.e^2*(Y.y/Y.k)*Y.L0*Y.U

def node : Node := ⟨Y.x,(Y.e*Y.B)^2,Y.K,Y.e*Y.T⟩
structure Good : Prop where
  pos : 0<Y.e
  p : 0<Y.p
  B : 0<Y.B
  Z : 0<Y.Z
  U : 0<Y.U
  K : 0<Y.K
  V : 0<Y.V
  real : 0<1-(Y.e*Y.X/Y.B)*(Y.e*Y.X/Y.B)
  front : 0<1-Y.x
structure Series : Prop where
  hA : |Y.A|<1
  hH : |Y.H|<1
  hG : |Y.G|<1
  hJ : |Y.J|<1
structure Small : Prop where
  alpha : |Y.e*Y.U|<1
  tilt : |Y.stride|<1
end Arc

variable {Y : Arc}
namespace Arc.Good
variable (H : Y.Good)
include H

omit H in
lemma x_eq : Y.x=Y.e^2*Y.X := by rw [Arc.x,sq]
lemma o : 0<Y.o := Real.sqrt_pos.mpr H.real
lemma y : 0<Y.y := mul_pos H.B H.o
lemma k : 0<Y.k := div_pos H.front H.y
lemma o_sq : Y.o^2=1-(Y.e*Y.X/Y.B)^2 := by rw [Arc.o,Real.sq_sqrt H.real.le,sq]
lemma ellipse : (Y.e*Y.B)^2=Y.x^2+(Y.e*Y.y)^2 := by
  have hb := H.B
  rw [x_eq,Arc.y,mul_pow Y.e (Y.B*Y.o),mul_pow Y.B,H.o_sq]
  field_simp
  ring
end Arc.Good

end PL01.Family.TwoQuery.Slate.Motion.High
