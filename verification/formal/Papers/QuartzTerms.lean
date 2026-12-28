import Papers.MapleTravel
import Papers.OasisAll
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion.High
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- High-parameter formulas, with the abscissa and the two switching
directions independent. X represents x/e² on this moving arc. -/
structure Arc where
  e : ℝ
  X : ℝ
  B : ℝ
  Z : ℝ
  U : ℝ
  K : ℝ
  V : ℝ
  T : ℝ

namespace Arc
variable (Y : Arc)
def c (_ : Arc) := Real.arctan 1
def half : ℝ := (2*Y.c)
def x : ℝ := ((Y.e*Y.e)*Y.X)
def o : ℝ := (Real.sqrt (1-(((Y.e*Y.X)/Y.B)*((Y.e*Y.X)/Y.B))))
def y : ℝ := (Y.B*Y.o)
def k : ℝ := ((1-Y.x)/Y.y)
def tau : ℝ := ((1-(Y.X/(Y.B*Y.B)))/Y.o)
def L0 : ℝ := (Real.sqrt ((Y.k*Y.k)+((((Y.e*Y.e)*Y.e)*((Y.e*Y.e)*Y.e))*(Y.V*Y.V))))
def L1 : ℝ := (Real.sqrt ((1/(Y.Z*Y.Z))+((((Y.e*Y.e)*Y.e)*((Y.e*Y.e)*Y.e))*(Y.T*Y.T))))
def W0 : ℝ := (1/(Real.sqrt ((Y.e*Y.e)+(Y.k*Y.k))))
def W1 : ℝ := (1/(Real.sqrt ((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))))
def v2 : ℝ := (1/(((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))+(((Y.e*Y.e)*(Y.e*Y.e))*(Y.tau*Y.tau))))
def R2 : ℝ := (1/(1+((Y.e*Y.U)*(Y.e*Y.U))))
def r2 : ℝ := (1/((1/(Y.B*Y.B))+((Y.e*Y.K)*(Y.e*Y.K))))
def P0 : ℝ := (1/((Y.e*Y.e)+(Y.L0*Y.L0)))
def P1 : ℝ := (1/(((Y.e/Y.B)*(Y.e/Y.B))+(Y.L1*Y.L1)))
def A : ℝ := ((Y.e*Y.Z)/Y.W0)
def H : ℝ := ((((Y.e*Y.e)*Y.e)*Y.W0)*Y.V)
def G : ℝ := (Y.e/(Y.B*Y.L1))
def J : ℝ := ((Y.e*Y.B)*Y.K)
def a0A : ℝ := (Y.W0*((Y.half-(Real.arctan Y.A))-(Real.arctan Y.H)))
def a0m0 : ℝ := (((Y.a0A+(Y.P0*(((Y.e*Y.e)*Y.e)*Y.V)))-((Y.e*Y.v2)/Y.Z))*(1/2))
def a0m1 : ℝ := ((Y.P0-((Y.e*Y.e)*Y.v2))*(1/2))
def a0m2 : ℝ := ((Y.W0*Y.W0)*(Y.a0A-Y.a0m0))
def c0A : ℝ := (1*((Y.half-(Real.arctan (Y.e/Y.L0)))-(Real.arctan (Y.e*Y.U))))
def c0m0 : ℝ := (((Y.c0A+((Y.R2*Y.e)*Y.U))-((Y.e*Y.P0)*Y.L0))*(1/2))
def c0m1 : ℝ := ((Y.R2-((Y.e*Y.e)*Y.P0))*(1/2))
def c0m2 : ℝ := ((1*1)*(Y.c0A-Y.c0m0))
def a1A : ℝ := (Y.W1*((Real.arctan (((Y.e*Y.e)*Y.W1)*Y.tau))-(Real.arctan ((((Y.e*Y.e)*Y.e)*Y.W1)*Y.T))))
def a1m0 : ℝ := (((Y.a1A+((Y.P1*((Y.e*Y.e)*Y.e))*Y.T))-(((Y.v2*Y.e)*Y.e)*Y.tau))*(1/2))
def a1m1 : ℝ := ((Y.P1-Y.v2)*(1/2))
def a1m2 : ℝ := ((Y.W1*Y.W1)*(Y.a1A-Y.a1m0))
def c1A : ℝ := (Y.B*((Y.half-(Real.arctan Y.G))-(Real.arctan Y.J)))
def c1m0 : ℝ := (((Y.c1A+((Y.r2*Y.e)*Y.K))-((Y.e*Y.P1)*Y.L1))*(1/2))
def c1m1 : ℝ := ((Y.r2-((Y.e*Y.e)*Y.P1))*(1/2))
def c1m2 : ℝ := ((Y.B*Y.B)*(Y.c1A-Y.c1m0))
def n : ℝ := (Y.a1m0+((((Y.e*Y.e)*Y.T)*Y.c1m0)/Y.L1))
def D : ℝ := ((Y.r2-((Y.e*Y.e)*Y.v2))*(1/2))
def P10 : ℝ := (((Y.X*Y.D)/(Y.B*Y.B))+(Y.o*Y.n))
def P11 : ℝ := (((Y.y*Y.D)/(Y.B*Y.B))-((Y.x*Y.n)/Y.B))
def P12 : ℝ := (((Y.e*Y.a1m1)/Y.Z)+(Y.c1m0/(Y.L1*Y.Z)))
def balance : ℝ := (((((((Y.c*(((0-(((Y.tau*Y.W0)*Y.B)*((Y.tau*Y.W0)*Y.B)))/(Y.W0+Y.B))+(((((Y.e*Y.e)*(Y.e*Y.e))*Y.B)*((Y.T*Y.Z)*(Y.T*Y.Z)))/((Y.L1*Y.Z)*((Y.L1*Y.Z)+1)))))+((Y.V*Y.c0m0)/Y.L0))-((((((Y.e*Y.e)*Y.e)*Y.P1)*Y.v2)*((Y.tau*Y.tau)-((Y.e*Y.T)*(Y.e*Y.T))))/(2*Y.Z)))-(((((Y.e*Y.e)*(Y.e*Y.e))*Y.e)*Y.Z)*((Y.T/Y.L1)*(Y.T/Y.L1))))+(((Y.e*((Y.Z*Y.Z)*Y.Z))*(((1/(1+(Y.A*Y.A)))+(realPhi 1 (Y.A*Y.A)))*(1/2)))/(Y.W0*Y.W0)))-(((((((Y.e*Y.e)*Y.e)*((Y.e*Y.e)*Y.e))*Y.e)*Y.W0)*(((Y.W0*Y.V)*(Y.W0*Y.V))*(Y.W0*Y.V)))*(((1/(1+(Y.H*Y.H)))-(realPhi 1 (Y.H*Y.H)))*(1/2))))-(((Y.e*Y.B)/(Y.L1*Y.Z))*(((((1/(Y.B*Y.L1))*(1/(Y.B*Y.L1)))*(1/(Y.B*Y.L1)))*(((1/(1+(Y.G*Y.G)))+(realPhi 1 (Y.G*Y.G)))*(1/2)))-((((Y.B*Y.K)*(Y.B*Y.K))*(Y.B*Y.K))*(((1/(1+(Y.J*Y.J)))-(realPhi 1 (Y.J*Y.J)))*(1/2))))))
def fixed : ℝ := ((Y.c-((((Y.e*Y.U)*(Y.e*Y.U))*(Y.e*Y.U))*((Y.R2-(realPhi 1 ((Y.e*Y.U)*(Y.e*Y.U))))*(1/2))))-((Real.arctan (Y.e*Y.B))*(1/2)))
def F : ℝ := ((1-Y.x)/Y.L0)
def f : ℝ := ((0-((Y.X*Y.X)+(((Y.e*Y.e)*(Y.e*Y.e))*((((Y.B*Y.y)*Y.V)/(1-Y.x))*(((Y.B*Y.y)*Y.V)/(1-Y.x))))))/((Y.F+Y.B)*(1+((((Y.e*Y.e)*Y.e)*((Y.e*Y.e)*Y.e))*((Y.V/Y.k)*(Y.V/Y.k))))))
def cor : ℝ := ((Y.f+(Y.B*Y.X))/(1-Y.x))
def h : ℝ := ((Y.e*Y.cor)/(1+(((Y.e*Y.e)*Y.B)/Y.L0)))
def stride : ℝ := ((Y.e*Y.e)*Y.h)
def merit : ℝ := ((Y.X*Y.X)+(((((Y.f*Y.fixed)-(((Y.F*Y.h)*(1-((Y.stride*Y.stride)*(realPhi 1 (Y.stride*Y.stride)))))*(1/2)))+(((((Y.e*Y.e)*Y.e)*Y.X)*Y.v2)*(1/2)))+((Y.e*Y.X)*Y.P10))/(1-Y.e)))
end Arc


end PL01.Family.TwoQuery.Slate.Motion.High
