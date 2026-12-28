import Papers.FlaxHalf
import Papers.OpalURead
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace Upper.Data
variable (Y : Data)

def namedT : ℝ := ((Y.X*Y.K)/(Y.Z*(Real.sqrt ((1-(((Y.X*(Y.e*Y.e))/Y.B)*((Y.X*(Y.e*Y.e))/Y.B)))-(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*((Y.X*Y.K)*(Y.X*Y.K)))))))
lemma expose_T : Y.T=Y.namedT := rfl
def c (_Y : Data) : ℝ := (Real.arctan 1)
def half : ℝ := (Y.c*2)
def x : ℝ := ((Y.e*Y.e)*(Y.e*Y.X))
def o : ℝ := (Real.sqrt (1-(((Y.e*(Y.e*Y.X))/Y.B)*((Y.e*(Y.e*Y.X))/Y.B))))
def y : ℝ := (Y.B*Y.o)
def k : ℝ := ((1-Y.x)/Y.y)
def tau : ℝ := ((1-((Y.e*Y.X)/(Y.B*Y.B)))/Y.o)
def L0 : ℝ := (Real.sqrt ((Y.k*Y.k)+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.V*Y.V))))
def L1 : ℝ := (Real.sqrt ((1/(Y.Z*Y.Z))+(((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))*(Y.T*Y.T))))
def W0 : ℝ := (1/(Real.sqrt ((Y.e*Y.e)+(Y.k*Y.k))))
def W1 : ℝ := (1/(Real.sqrt ((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))))
def v2 : ℝ := (1/(((1/(Y.Z*Y.Z))+((Y.e/Y.B)*(Y.e/Y.B)))+(((Y.e*Y.e)*(Y.e*Y.e))*(Y.tau*Y.tau))))
def P0 : ℝ := (1/((Y.e*Y.e)+(Y.L0*Y.L0)))
def P1 : ℝ := (1/(((Y.e/Y.B)*(Y.e/Y.B))+(Y.L1*Y.L1)))
def A : ℝ := ((Y.e*Y.Z)/Y.W0)
def H : ℝ := (Y.V*((Y.e*(Y.e*Y.e))*Y.W0))
def G : ℝ := (Y.e/(Y.B*Y.L1))
def J : ℝ := (Y.K*(Y.e*Y.B))
def a0A : ℝ := (Y.W0*((Y.half-(Real.arctan Y.A))-(Real.arctan Y.H)))
def a0m0 : ℝ := ((((Y.P0*(Y.V*(Y.e*(Y.e*Y.e))))+Y.a0A)-((Y.e*Y.v2)/Y.Z))*(1/2))
def a0m1 : ℝ := ((1/2)*(Y.P0-((Y.e*Y.e)*Y.v2)))
def a0m2 : ℝ := ((Y.W0*Y.W0)*(Y.a0A-Y.a0m0))
def c0A : ℝ := (1*((Y.half-(Real.arctan (Y.e/Y.L0)))-(Real.arctan (Y.e*Y.U))))
def c0m0 : ℝ := ((1/2)*(((Y.U*(Y.e*Y.R2))+Y.c0A)-(Y.L0*(Y.e*Y.P0))))
def c0m1 : ℝ := ((1/2)*(Y.R2-((Y.e*Y.e)*Y.P0)))
def c0m2 : ℝ := ((1*1)*(Y.c0A-Y.c0m0))
def a1A : ℝ := (Y.W1*((Real.arctan (Y.tau*((Y.e*Y.e)*Y.W1)))-(Real.arctan (Y.T*((Y.e*(Y.e*Y.e))*Y.W1)))))
def a1m0 : ℝ := ((1/2)*(((Y.T*((Y.e*(Y.e*Y.e))*Y.P1))+Y.a1A)-(Y.tau*(Y.e*(Y.e*Y.v2)))))
def a1m1 : ℝ := ((1/2)*(Y.P1-Y.v2))
def a1m2 : ℝ := ((Y.W1*Y.W1)*(Y.a1A-Y.a1m0))
def c1A : ℝ := (Y.B*((Y.half-(Real.arctan Y.G))-(Real.arctan Y.J)))
def c1m0 : ℝ := ((1/2)*(((Y.K*(Y.e*Y.r2))+Y.c1A)-(Y.L1*(Y.e*Y.P1))))
def c1m1 : ℝ := ((1/2)*(Y.r2-((Y.e*Y.e)*Y.P1)))
def c1m2 : ℝ := ((Y.B*Y.B)*(Y.c1A-Y.c1m0))
def n : ℝ := (Y.a1m0+((Y.c1m0*((Y.e*Y.e)*Y.T))/Y.L1))
def D : ℝ := ((1/2)*(Y.r2-((Y.e*Y.e)*Y.v2)))
def P10 : ℝ := ((((Y.e*Y.X)*Y.D)/(Y.B*Y.B))+(Y.o*Y.n))
def P11 : ℝ := (((Y.y*Y.D)/(Y.B*Y.B))-((Y.x*Y.n)/Y.B))
def P12 : ℝ := (((Y.e*Y.a1m1)/Y.Z)+(Y.c1m0/(Y.Z*Y.L1)))
def g : ℝ := (Y.y/Y.k)
def gam : ℝ := ((Y.X*Y.o)/Y.T)
def iv : ℝ := (((Y.g*(Y.V*((Y.e*Y.e)*(Y.e*Y.e))))/Y.Z)+(Y.gam/(Y.Z*Y.Z)))
def qU : ℝ := ((Y.U*(Y.y*Y.L0))/Y.k)
def J11 : ℝ := (Y.g*((Y.a0m2*(Y.k*(Y.k*(Y.V*((Y.e*Y.e)*(Y.e*Y.e))))))+(Y.c0m0*((Y.k*Y.k)/Y.L0))))
def J22 : ℝ := (Y.g*((Y.a0m0*(Y.V*((Y.e*Y.e)*(Y.e*Y.e))))+(Y.c0m0*((Y.V*(Y.V*((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))))/Y.L0))))
def z1 : ℝ := ((Y.X*(Y.e*(0-Y.e)))/Y.B)
def H11 : ℝ := (Y.gam*(((Y.T*((Y.e*Y.e)*(Y.e*Y.e)))*(((((Y.e*Y.y)/(Y.B*Y.B))*(Y.a1m2*((Y.e*Y.y)/(Y.B*Y.B))))+(Y.z1*(((Y.e*Y.y)/(Y.B*Y.B))*(2*Y.a1m1))))+(Y.z1*(Y.a1m0*Y.z1))))+(Y.L1*((((Y.y/(Y.B*Y.B))*(Y.c1m2*(Y.y/(Y.B*Y.B))))+(((Y.z1*((Y.e*(Y.e*Y.e))*Y.T))/Y.L1)*((Y.y/(Y.B*Y.B))*(2*Y.c1m1))))+(((Y.z1*((Y.e*(Y.e*Y.e))*Y.T))/Y.L1)*(Y.c1m0*((Y.z1*((Y.e*(Y.e*Y.e))*Y.T))/Y.L1)))))))
def H22 : ℝ := (Y.gam*(((Y.T*((Y.e*Y.e)*(Y.e*Y.e)))*((((1/Y.Z)*(Y.a1m2*(1/Y.Z)))+(0*((2*Y.a1m1)*(1/Y.Z))))+(0*(Y.a1m0*0))))+(Y.L1*(((0*(Y.c1m2*0))+((1/(Y.Z*Y.L1))*(0*(2*Y.c1m1))))+((1/(Y.Z*Y.L1))*(Y.c1m0*(1/(Y.Z*Y.L1))))))))
def eq0 : ℝ := ((((Y.e*(Y.k*Y.a0m1))+(Y.c0m0*(Y.k/Y.L0)))-(Y.e*Y.P11))-(Y.y*Y.p))
lemma expose_eq0 : Y.res0=Y.eq0 := rfl
def eq1 : ℝ := (((((((Y.c*(((0-((Y.B*(Y.tau*Y.W0))*(Y.B*(Y.tau*Y.W0))))/(Y.B+Y.W0))+(((Y.B*((Y.e*Y.e)*(Y.e*Y.e)))*((Y.Z*Y.T)*(Y.Z*Y.T)))/((Y.Z*Y.L1)*(1+(Y.Z*Y.L1))))))+((Y.V*Y.c0m0)/Y.L0))-(((Y.v2*((Y.e*(Y.e*Y.e))*Y.P1))*((Y.tau*Y.tau)-((Y.e*Y.T)*(Y.e*Y.T))))/(Y.Z*2)))-((Y.Z*(Y.e*((Y.e*Y.e)*(Y.e*Y.e))))*((Y.T/Y.L1)*(Y.T/Y.L1))))+(((Y.e*(Y.Z*(Y.Z*Y.Z)))*((1/2)*((1/(1+(Y.A*Y.A)))+(realPhi 1 (Y.A*Y.A)))))/(Y.W0*Y.W0)))-(((Y.W0*(Y.e*((Y.e*(Y.e*Y.e))*(Y.e*(Y.e*Y.e)))))*((Y.V*Y.W0)*((Y.V*Y.W0)*(Y.V*Y.W0))))*((1/2)*((1/(1+(Y.H*Y.H)))-(realPhi 1 (Y.H*Y.H))))))-(((Y.e*Y.B)/(Y.Z*Y.L1))*((((1/(Y.B*Y.L1))*((1/(Y.B*Y.L1))*(1/(Y.B*Y.L1))))*((1/2)*((1/(1+(Y.G*Y.G)))+(realPhi 1 (Y.G*Y.G)))))-(((Y.B*Y.K)*((Y.B*Y.K)*(Y.B*Y.K)))*((1/2)*((1/(1+(Y.J*Y.J)))-(realPhi 1 (Y.J*Y.J))))))))
lemma expose_eq1 : Y.res1=Y.eq1 := rfl
def eq2 : ℝ := ((Y.qU*((Y.e*Y.R2)+Y.p))-(Y.iv*(((Y.e*Y.v2)+(Y.P12*(Y.Z*2)))-((Y.Z*Y.Z)*Y.p))))
lemma expose_eq2 : Y.res2=Y.eq2 := rfl
def eq3 : ℝ := ((Y.J11+Y.H11)-((2*Y.p)*(Y.y*Y.y)))
lemma expose_eq3 : Y.res3=Y.eq3 := rfl
def eq4 : ℝ := ((Y.J22+Y.H22)-(Y.iv*((Y.Z*Y.Z)*Y.p)))
lemma expose_eq4 : Y.res4=Y.eq4 := rfl
def eq5 : ℝ := (((Y.P10+(((Y.V*(Y.e*(Y.e*Y.e)))*Y.a0m2)-Y.a0m1))+((Y.X*Y.H11)/(Y.y*Y.y)))+(((Y.e*Y.X)*Y.P11)/Y.y))
lemma expose_eq5 : Y.res5=Y.eq5 := rfl
def integral : ℝ := ((Y.g*((Y.a0A*(Y.V*((Y.e*Y.e)*(Y.e*Y.e))))+(Y.L0*Y.c0A)))+(Y.gam*((Y.a1A*(Y.T*((Y.e*Y.e)*(Y.e*Y.e))))+(Y.L1*Y.c1A))))
def namedrate : ℝ := (Y.integral/(Y.iv*(Y.p*((Y.e*Y.R2)+Y.p))))
lemma expose_rate : Y.rate=Y.namedrate := rfl
def excess : ℝ := (((Y.a1m1/(Y.B*Y.B))-(((Y.e*Y.X)*Y.a1m0)/(Y.B*Y.y)))-(((Y.e*(Y.e*Y.e))*Y.T)*((Y.a1m2/(Y.B*Y.B))-(((Y.e*Y.X)*Y.a1m1)/(Y.B*Y.y)))))
def namedsep : ℝ := (((((((Y.r2*(Y.R2*(((Y.B*Y.K)*(Y.B*Y.K))-(Y.U*Y.U))))/(2*(Y.B*Y.B)))+((1/2)*(Y.v2*((1/(Y.B*Y.B))-(Y.e*Y.e)))))-(Y.X*Y.p))-(((Y.e*Y.X)*Y.D)/(Y.B*Y.B)))+((Y.n*(((Y.e*Y.X)/(Y.B*Y.B))+((((Y.e*Y.e)*(Y.e*Y.e))*((Y.X/Y.B)*(Y.X/Y.B)))-1)))/Y.o))+((Y.gam*Y.excess)/((Y.Z*Y.Z)*Y.iv)))
lemma expose_sep : Y.sep=Y.namedsep := rfl
def namedside : ℝ := (1-(Y.e*Y.B))
lemma expose_side : Y.side=Y.namedside := rfl
def namedloss : ℝ := (Y.R2-((Y.e*Y.e)*Y.r2))
lemma expose_loss : Y.loss=Y.namedloss := rfl
def namedbefore : ℝ := (Y.tau-(Y.e*Y.T))
lemma expose_before : Y.before=Y.namedbefore := rfl
def namedtail : ℝ := ((1/Y.Z)-(Y.K*(Y.e*Y.e)))
lemma expose_tail : Y.tail=Y.namedtail := rfl
def namedd : ℝ := ((((1/2)*(Y.R2-(((Y.e*Y.e)*(Y.e*Y.e))*Y.v2)))-((Y.e*Y.e)*Y.P10))-(Y.X*((Y.e*Y.e)*Y.p)))
lemma expose_d : Y.d=Y.namedd := rfl
def namedstart : ℝ := (1-(Y.Z*(Y.V*((Y.e*Y.e)*(Y.e*Y.e)))))
lemma expose_start : Y.start=Y.namedstart := rfl
def namedpost : ℝ := (Y.L0-(Y.U*(Y.e*Y.e)))
lemma expose_post : Y.post=Y.namedpost := rfl
def namedscore : ℝ := (Y.qU/Y.iv)
lemma expose_score : Y.score=Y.namedscore := rfl
def namedrate1 : ℝ := (Y.rate-1)
lemma expose_rate1 : Y.rate1=Y.namedrate1 := rfl
def namedtrend : ℝ := (Y.e+Y.rate)
lemma expose_trend : Y.trend=Y.namedtrend := rfl

end Upper.Data
end PL01.Family.TwoQuery.Slate
