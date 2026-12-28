import Papers.CedarDelta
import Papers.CedarSimple
namespace PL01.Family.TwoQuery.Slate.Delta
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
local instance : NeZero cfg.n := ⟨by decide +kernel⟩
structure Data where
  e : ℝ
  v : Point cfg
namespace Data
variable (Y : Data)
def X : ℝ := (Y.v 0)
def B : ℝ := (Y.v 1)
def C : ℝ := (Y.v 2)
def d : ℝ := (Y.v 3)
def D : ℝ := (Y.v 4)
def x : ℝ := (Y.e*Y.X)
def y : ℝ := (Real.sqrt (Y.B-(Y.x*Y.x)))
def b : ℝ := (Real.sqrt Y.B)
def o : ℝ := (Y.y/Y.b)
def tau : ℝ := ((1-(Y.x/Y.B))/Y.o)
def t : ℝ := (Y.tau-(Y.e*Y.D))
def w : ℝ := (Real.sqrt (1/((1/Y.B)+(1/Y.C))))
def r2 : ℝ := (1/((1/(1/((1/Y.B)+(1/Y.C))))+(Y.t*Y.t)))
def V2 : ℝ := (1/((1/(1/((1/Y.B)+(1/Y.C))))+(Y.tau*Y.tau)))
def z0 : ℝ := ((Y.D*Y.w)/(1+(Y.t*(Y.tau*(1/((1/Y.B)+(1/Y.C)))))))
def angle : ℝ := ((Y.w*Y.z0)*(1-(((Y.e*Y.z0)*(Y.e*Y.z0))*(realPhi 1 ((Y.e*Y.z0)*(Y.e*Y.z0))))))
def I : ℝ := ((((realPhi 1 ((Y.e*Y.z0)*(Y.e*Y.z0)))*((Y.e*Y.w)*(Y.z0*(Y.z0*Y.z0))))+(Y.r2*(Y.t*(Y.w*(Y.D*Y.z0)))))*(1/2))
def m1 : ℝ := ((1/2)*(Y.V2*(Y.r2*(Y.D*(Y.tau+Y.t)))))
def m0 : ℝ := ((Y.tau*Y.m1)-(Y.e*Y.I))
def m2 : ℝ := ((1/((1/Y.B)+(1/Y.C)))*(Y.angle-Y.m0))
def S : ℝ := (Y.B+(Y.d*Y.x))
def res0 : ℝ := (((Y.d+Y.x)-Y.S)-(Y.o*Y.I))
def res1 : ℝ := (((1-Y.x)*(Y.C+(1+(Y.S*2))))-(Y.D*(Y.o*(Y.X*(Y.r2-(Y.C*(Y.e*Y.e)))))))
def res2 : ℝ := ((Y.X*Y.m2)-((Y.C*Y.C)*(Y.o-(Y.x*Y.t))))
def res3 : ℝ := (((Y.X*Y.o)*(((Y.m2*((Y.y/Y.B)*(Y.y/Y.B)))-(Y.m1*((Y.x*(Y.o*2))/Y.B)))+(Y.m0*((Y.x*Y.x)/Y.B))))-(Y.y*(Y.y*2)))
def res4 : ℝ := ((Y.d-Y.x)-(Y.X*((Y.m1/Y.B)-((Y.x*Y.m0)/(Y.y*Y.b)))))
def c : ℝ := (Y.d+(Y.x*2))
def R2 : ℝ := (Y.r2+(Y.S*((Y.e*Y.e)*2)))
def z : ℝ := (Real.sqrt Y.C)
def W2 : ℝ := (Y.S/(1+Y.S))
def K : ℝ := (Real.sqrt ((1/Y.R2)-(1/Y.W2)))
def mon : ℝ := ((Y.S*2)-Y.c)
def less : ℝ := (1-Y.S)
def term149 : ℝ := ((((Real.sqrt Y.W2)*((((Y.D*(Y.tau+Y.t))+((Y.X*(Y.mon+(Y.x*Y.less)))/(Y.y*(Y.y*Y.S))))+((Y.S*(Y.e*2))/(Y.r2*Y.R2)))/(Y.K+(1/Y.z))))/(1+((Y.W2*Y.K)/Y.z)))*(((Real.sqrt Y.W2)*((((Y.D*(Y.tau+Y.t))+((Y.X*(Y.mon+(Y.x*Y.less)))/(Y.y*(Y.y*Y.S))))+((Y.S*(Y.e*2))/(Y.r2*Y.R2)))/(Y.K+(1/Y.z))))/(1+((Y.W2*Y.K)/Y.z))))
def term153 : ℝ := ((Y.e*(((Real.sqrt Y.W2)*((((Y.D*(Y.tau+Y.t))+((Y.X*(Y.mon+(Y.x*Y.less)))/(Y.y*(Y.y*Y.S))))+((Y.S*(Y.e*2))/(Y.r2*Y.R2)))/(Y.K+(1/Y.z))))/(1+((Y.W2*Y.K)/Y.z))))*(Y.e*(((Real.sqrt Y.W2)*((((Y.D*(Y.tau+Y.t))+((Y.X*(Y.mon+(Y.x*Y.less)))/(Y.y*(Y.y*Y.S))))+((Y.S*(Y.e*2))/(Y.r2*Y.R2)))/(Y.K+(1/Y.z))))/(1+((Y.W2*Y.K)/Y.z)))))
def term156 : ℝ := (((((Y.D*(Y.tau+Y.t))+((Y.X*(Y.mon+(Y.x*Y.less)))/(Y.y*(Y.y*Y.S))))+((Y.S*(Y.e*2))/(Y.r2*Y.R2)))/(Y.K+(1/Y.z)))*(((Real.sqrt Y.W2)*((((Y.D*(Y.tau+Y.t))+((Y.X*(Y.mon+(Y.x*Y.less)))/(Y.y*(Y.y*Y.S))))+((Y.S*(Y.e*2))/(Y.r2*Y.R2)))/(Y.K+(1/Y.z))))/(1+((Y.W2*Y.K)/Y.z))))
def term161 : ℝ := (Y.z*((((Y.e*(Real.sqrt Y.W2))*((((Real.sqrt Y.W2)*((((Y.D*(Y.tau+Y.t))+((Y.X*(Y.mon+(Y.x*Y.less)))/(Y.y*(Y.y*Y.S))))+((Y.S*(Y.e*2))/(Y.r2*Y.R2)))/(Y.K+(1/Y.z))))/(1+((Y.W2*Y.K)/Y.z)))*Y.term149))*(realPhi 1 Y.term153))+(Y.R2*(Y.K*((Real.sqrt Y.W2)*Y.term156)))))
def F : ℝ := ((1/2)*Y.term161)
def j : ℝ := ((Y.o*Y.o)-(((Y.x*Y.o)*((1/Y.C)+(Y.t*Y.t)))/Y.t))
def cap : ℝ := (1-((Y.X*(Y.mon+(Y.x*Y.less)))/(Y.y*(Y.y*((Y.D*(Y.tau+Y.t))*Y.S)))))
def rate : ℝ := ((Y.angle*(Y.o*(Y.X*(((Y.e*Y.e)+1)*((Y.e*Y.e)+1)))))/(((Y.e*Y.e)+Y.R2)*((1-Y.x)+(Y.D*(Y.e*(Y.x*Y.o))))))
def sep : ℝ := (Y.d-(((Y.X*Y.o)*((Y.m2/Y.B)-((Y.x*Y.m1)/(Y.y*Y.b))))/(Y.C*((1-Y.x)+(Y.D*(Y.e*(Y.x*Y.o)))))))
def Kr : ℝ := (Real.sqrt ((1/Y.R2)-(1/(1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y)))))))
def term211 : ℝ := ((((Real.sqrt (1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y)))))*(((Y.D*(Y.tau+Y.t))+((Y.S*(Y.e*2))/(Y.r2*Y.R2)))/((1/Y.z)+Y.Kr)))/(1+(((1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y))))*Y.Kr)/Y.z)))*(((Real.sqrt (1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y)))))*(((Y.D*(Y.tau+Y.t))+((Y.S*(Y.e*2))/(Y.r2*Y.R2)))/((1/Y.z)+Y.Kr)))/(1+(((1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y))))*Y.Kr)/Y.z))))
def term215 : ℝ := ((Y.e*(((Real.sqrt (1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y)))))*(((Y.D*(Y.tau+Y.t))+((Y.S*(Y.e*2))/(Y.r2*Y.R2)))/((1/Y.z)+Y.Kr)))/(1+(((1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y))))*Y.Kr)/Y.z))))*(Y.e*(((Real.sqrt (1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y)))))*(((Y.D*(Y.tau+Y.t))+((Y.S*(Y.e*2))/(Y.r2*Y.R2)))/((1/Y.z)+Y.Kr)))/(1+(((1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y))))*Y.Kr)/Y.z)))))
def term217 : ℝ := (((Y.e*(Real.sqrt (1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y))))))*((((Real.sqrt (1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y)))))*(((Y.D*(Y.tau+Y.t))+((Y.S*(Y.e*2))/(Y.r2*Y.R2)))/((1/Y.z)+Y.Kr)))/(1+(((1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y))))*Y.Kr)/Y.z)))*Y.term211))*(realPhi 1 Y.term215))
def term219 : ℝ := ((Real.sqrt (1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y)))))*((((Y.D*(Y.tau+Y.t))+((Y.S*(Y.e*2))/(Y.r2*Y.R2)))/((1/Y.z)+Y.Kr))*(((Real.sqrt (1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y)))))*(((Y.D*(Y.tau+Y.t))+((Y.S*(Y.e*2))/(Y.r2*Y.R2)))/((1/Y.z)+Y.Kr)))/(1+(((1/(1+(((1-Y.x)/Y.y)*((1-Y.x)/Y.y))))*Y.Kr)/Y.z)))))
def Fr : ℝ := ((1/2)*(Y.z*(Y.term217+(Y.R2*(Y.Kr*Y.term219)))))
def oneB : ℝ := (1-Y.B)
def notX : ℝ := (Y.B-Y.x)
def low : ℝ := (((1/Y.B)+(Y.t*Y.t))-(1/(Y.S-((Y.c*Y.c)*(1/8)))))
def reach : ℝ := ((((1/Y.r2)-(1/Y.C))-1)-((1-(Y.c-Y.S))/Y.S))
def dec : ℝ := (2-Y.c)
def disc : ℝ := (Y.S-((Y.c*Y.c)*(1/4)))
def across : ℝ := ((Y.c-Y.S)-Y.x)
def wr : ℝ := (Y.W2-Y.R2)
def allow : ℝ := (Y.S-Y.F)
def free : ℝ := (Y.S-Y.Fr)
end Data

variable {v : ℝ → Point cfg} {s : ℝ}
def atE (v : ℝ → Point cfg) (s : ℝ) : Data := ⟨s,v s⟩
def Runs (v : ℝ → Point cfg) (s : ℝ) := Follows cfg system tests v s
namespace Runs
variable (H : Runs v s)
include H
lemma eq0 : (atE v s).res0=0 := by
  exact Follows.entry H (0 : Fin cfg.n)
lemma eq1 : (atE v s).res1=0 := by
  exact Follows.entry H (1 : Fin cfg.n)
lemma eq2 : (atE v s).res2=0 := by
  exact Follows.entry H (2 : Fin cfg.n)
lemma eq3 : (atE v s).res3=0 := by
  exact Follows.entry H (3 : Fin cfg.n)
lemma eq4 : (atE v s).res4=0 := by
  exact Follows.entry H (4 : Fin cfg.n)
lemma X_pos : Test.fact (fun t => (atE v t).X) s .pos := by
  exact Follows.verdict H (e:=obs 0) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=0) (by decide))
lemma B_pos : Test.fact (fun t => (atE v t).B) s .pos := by
  exact Follows.verdict H (e:=obs 1) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=1) (by decide))
lemma C_pos : Test.fact (fun t => (atE v t).C) s .pos := by
  exact Follows.verdict H (e:=obs 2) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=2) (by decide))
lemma d_pos : Test.fact (fun t => (atE v t).d) s .pos := by
  exact Follows.verdict H (e:=obs 3) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=3) (by decide))
lemma D_pos : Test.fact (fun t => (atE v t).D) s .pos := by
  exact Follows.verdict H (e:=obs 4) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=4) (by decide))
lemma t_pos : Test.fact (fun t => (atE v t).t) s .pos := by
  exact Follows.verdict H (e:=obs 5) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=5) (by decide))
lemma S_pos : Test.fact (fun t => (atE v t).S) s .pos := by
  exact Follows.verdict H (e:=obs 6) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=6) (by decide))
lemma less_pos : Test.fact (fun t => (atE v t).less) s .pos := by
  exact Follows.verdict H (e:=obs 7) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=7) (by decide))
lemma across_pos : Test.fact (fun t => (atE v t).across) s .pos := by
  exact Follows.verdict H (e:=obs 8) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=8) (by decide))
lemma dec_pos : Test.fact (fun t => (atE v t).dec) s .pos := by
  exact Follows.verdict H (e:=obs 9) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=9) (by decide))
lemma low_pos : Test.fact (fun t => (atE v t).low) s .pos := by
  exact Follows.verdict H (e:=obs 10) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=10) (by decide))
lemma wr_pos : Test.fact (fun t => (atE v t).wr) s .pos := by
  exact Follows.verdict H (e:=obs 11) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=11) (by decide))
lemma reach_pos : Test.fact (fun t => (atE v t).reach) s .pos := by
  exact Follows.verdict H (e:=obs 12) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=12) (by decide))
lemma disc_pos : Test.fact (fun t => (atE v t).disc) s .pos := by
  exact Follows.verdict H (e:=obs 13) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=13) (by decide))
lemma oneB_pos : Test.fact (fun t => (atE v t).oneB) s .pos := by
  exact Follows.verdict H (e:=obs 14) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=14) (by decide))
lemma notX_pos : Test.fact (fun t => (atE v t).notX) s .pos := by
  exact Follows.verdict H (e:=obs 15) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=15) (by decide))
lemma cap_pos : Test.fact (fun t => (atE v t).cap) s .pos := by
  exact Follows.verdict H (e:=obs 16) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=16) (by decide))
lemma rate_pos : Test.fact (fun t => (atE v t).rate) s .pos := by
  exact Follows.verdict H (e:=obs 17) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=17) (by decide))
lemma mon_up : Test.fact (fun t => (atE v t).mon) s .up := by
  exact Follows.verdict H (e:=obs 18) (k:=.up) (by
    exact List.getElem_mem (l:=tests) (n:=18) (by decide))
lemma free_up : Test.fact (fun t => (atE v t).free) s .up := by
  exact Follows.verdict H (e:=obs 19) (k:=.up) (by
    exact List.getElem_mem (l:=tests) (n:=19) (by decide))
lemma j_down : Test.fact (fun t => (atE v t).j) s .down := by
  exact Follows.verdict H (e:=obs 20) (k:=.down) (by
    exact List.getElem_mem (l:=tests) (n:=20) (by decide))
lemma rate_down : Test.fact (fun t => (atE v t).rate) s .down := by
  exact Follows.verdict H (e:=obs 21) (k:=.down) (by
    exact List.getElem_mem (l:=tests) (n:=21) (by decide))
lemma sep_down : Test.fact (fun t => (atE v t).sep) s .down := by
  exact Follows.verdict H (e:=obs 22) (k:=.down) (by
    exact List.getElem_mem (l:=tests) (n:=22) (by decide))
lemma allow_posOrUp : Test.fact (fun t => (atE v t).allow) s .posOrUp := by
  exact Follows.verdict H (e:=obs 23) (k:=.posOrUp) (by
    exact List.getElem_mem (l:=tests) (n:=23) (by decide))
end Runs
end
end PL01.Family.TwoQuery.Slate.Delta
