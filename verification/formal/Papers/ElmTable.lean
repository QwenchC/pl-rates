import Papers.ElmTest
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

/-- A row of the shape equations in physical units. The last coefficients
are kept explicit to accommodate both compact charts. -/
structure Chart where
  a : ℝ
  x : ℝ
  B : ℝ
  C : ℝ
  y : ℝ
  b : ℝ
  z : ℝ
  k : ℝ
  o : ℝ
  τ : ℝ
  W : ℝ
  w : ℝ
  s : ℝ
  t : ℝ
  L : ℝ
  l : ℝ
  α : ℝ
  β : ℝ
  r2 : ℝ
  R2 : ℝ
  S : ℝ
  γ : ℝ
  g : ℝ
  j : ℝ
  inv : ℝ
  d : ℝ
  q : ℝ
  qU : ℝ

namespace Chart
variable (Y : Chart)
def R := Pattern.reach 1 Y.α
def r := Pattern.reach Y.b Y.β
def V := Pattern.reach Y.W (1/Y.z)
def Q := Y.qU/Y.inv
def F₀ := f₀ Y.x Y.L Y.α
def F₂ := f₂ Y.z Y.W Y.s Y.L Y.α
def J₀ := j₀ Y.o Y.w Y.τ Y.t Y.b Y.l Y.β
def J₂ := j₂ Y.b Y.l Y.β
def yy₀ := Lyy Y.g Y.k Y.s Y.L Y.W Y.α Y.z
def yy₁ := Ryy Y.γ Y.x Y.y Y.b Y.w Y.t Y.τ Y.l Y.β
def zz₀ := Lzz Y.g Y.s Y.L Y.W Y.α Y.z
def zz₁ := Rzz Y.γ Y.z Y.b Y.w Y.t Y.τ Y.l Y.β
def xy := Lyx Y.g Y.s Y.L Y.W Y.α Y.z+
    Y.x*Y.yy₁/Y.y^2+Y.x*Ry Y.x Y.y Y.b Y.w Y.t Y.τ Y.l Y.β/Y.y

structure Frame : Prop where
  pos : 0<Y.a
  x0 : 0<Y.x
  xB : Y.x<Y.B
  B1 : Y.B<1
  side : 0<Y.y
  base : 0<Y.b
  height : 0<Y.z
  b2 : Y.b^2=Y.B
  z2 : Y.z^2=Y.C
  ellipse : Y.B=Y.x^2+Y.y^2
  cent : Y.x+Y.y*Y.k=1
  orient : Y.o=Y.y/Y.b
  angle : Y.x/Y.B+Y.τ*Y.o=1
  pw : 0<Y.w
  pW : 0<Y.W
  left : 1/Y.W^2=1+Y.k^2
  right : 1/Y.w^2=1/Y.B+1/Y.C
  tap : 0<Y.t
  before : Y.t<Y.τ
  beta : 0<Y.β
  alpha : 0<Y.α
  last : 0<Y.l
  single : Y.l^2=Y.t^2+1/Y.C
  order : Y.β≤Y.l
  small : Y.r2=1/(1/Y.B+Y.β^2)
  large : Y.R2=1/(1+Y.α^2)
  total : Y.R2=Y.r2+2*Y.a*Y.S

structure Leave : Prop where
  head : 0≤Y.s
  top : Y.s<1/Y.z
  length : Y.L^2=Y.k^2+Y.s^2
  long : Y.α≤Y.L

structure Mass : Prop where
  first : (Y.g=0 ∧ Y.L=Y.α) ∨ Y.g=Y.y/Y.k
  second : Y.γ=Y.x*Y.o/Y.t
  atom : 0≤Y.j
  level : Y.j=Y.o^2-Y.γ*Y.l*Y.β
  face : Y.j=0 ∨ Y.l=Y.β
  norm : Y.inv=Y.g*Y.s/Y.z+Y.γ/Y.C+Y.j
  tilt : Y.qU=if Y.g=0 then 1-Y.x else Y.g*Y.L*Y.α

structure Contact : Prop where
  offer : Y.q=Y.r2/2-Y.J₂
  step : Y.d=Y.S-Y.x+Y.J₀/Y.a
  positive : 0<Y.d
  match₀ : Y.S-Y.d*Y.x-Y.B-Y.F₀/Y.a=0
  match₂ : 0≤Y.R2/2-Y.q-Y.F₂
  active : Y.g*Y.s=0 ∨ Y.R2/2-Y.q=Y.F₂

structure Equations : Prop where
  value : (Y.a+Y.R2)*Y.qU=(2*Y.q-Y.a*Y.C)*Y.inv
  yy : Y.yy₀+Y.yy₁=2*Y.a*Y.y^2
  zz : Y.zz₀+Y.zz₁=Y.a*Y.C*Y.inv
  xy : Y.xy=Y.a*(Y.d+Y.x)

structure Root : Prop extends Y.Frame,Y.Leave,Y.Mass,Y.Contact,Y.Equations

end Chart

end PL01.Family.TwoQuery.Slate
