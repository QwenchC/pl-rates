import Papers.CedarAlpha
import Papers.CedarSimple
namespace PL01.Family.TwoQuery.Slate.Alpha
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
local instance : NeZero cfg.n := ⟨by decide +kernel⟩
structure Data where
  e : ℝ
  v : Point cfg
namespace Data
variable (Y : Data)
def x : ℝ := (Y.v 0)
def B : ℝ := (Y.v 1)
def C : ℝ := (Y.v 2)
def S : ℝ := (Y.v 3)
def beta : ℝ := (Y.v 4)
def s : ℝ := (Y.v 5)
def y : ℝ := (Real.sqrt (Y.B-(Y.x*Y.x)))
def b : ℝ := (Real.sqrt Y.B)
def z : ℝ := (Real.sqrt Y.C)
def k : ℝ := ((1-Y.x)/Y.y)
def o : ℝ := (Y.y/Y.b)
def tau : ℝ := ((1-(Y.x/Y.B))/Y.o)
def t : ℝ := ((Y.x*Y.beta)/(Y.z*(Real.sqrt ((Y.o*Y.o)-((Y.x*Y.beta)*(Y.x*Y.beta))))))
def w : ℝ := (1/(Real.sqrt ((1/Y.B)+(1/Y.C))))
def W : ℝ := (1/(Real.sqrt (1+(Y.k*Y.k))))
def r2 : ℝ := (1/((1/Y.B)+(Y.beta*Y.beta)))
def R2 : ℝ := (Y.r2+(Y.S*((Y.e*Y.e)*2)))
def alpha : ℝ := (Real.sqrt ((1/Y.R2)-1))
def L : ℝ := (Real.sqrt ((Y.k*Y.k)+(Y.s*Y.s)))
def l : ℝ := (Real.sqrt ((1/Y.C)+(Y.t*Y.t)))
def head : ℝ := ((1/Y.z)-Y.s)
def wide : ℝ := (Y.L-Y.alpha)
def next : ℝ := (Y.tau-Y.t)
def post : ℝ := (Y.l-Y.beta)
def J2 : ℝ := (((1/2)*(((1/((Y.beta*Y.beta)+(1/(Y.b*Y.b))))*Y.post)-(Y.b*(Real.arctan ((Y.b*Y.post)/(1+(Y.beta*(Y.l*(Y.b*Y.b)))))))))/Y.l)
def J0 : ℝ := (Y.o*((((1/2)*(((1/((Y.t*Y.t)+(1/(Y.w*Y.w))))*Y.next)-(Y.w*(Real.arctan ((Y.w*Y.next)/(1+(Y.t*(Y.tau*(Y.w*Y.w)))))))))+(Y.next*((1/2)*((1/((Y.beta*Y.beta)+(1/(Y.b*Y.b))))-(1/((1/(Y.b*Y.b))+(Y.l*Y.l)))))))+(Y.t*Y.J2)))
def d : ℝ := ((Y.S-Y.x)+(Y.J0/(Y.e*Y.e)))
def term181 : ℝ := (((Y.z*((1/2)*(((1/((Y.s*Y.s)+(1/(Y.W*Y.W))))*Y.head)-(Y.W*(Real.arctan ((Y.W*Y.head)/(1+(Y.s*((1/Y.z)*(Y.W*Y.W))))))))))+(((1/2)*((1/((1/(1*1))+(Y.alpha*Y.alpha)))-(1/((1/(1*1))+(Y.L*Y.L)))))*(1-(Y.s*Y.z))))+((((1/2)*(((1/((1/(1*1))+(Y.alpha*Y.alpha)))*Y.wide)-(1*(Real.arctan ((1*Y.wide)/(1+(Y.alpha*(Y.L*(1*1)))))))))*(Y.s*Y.z))/Y.L))
def res0 : ℝ := (((Y.S-(Y.x*Y.d))-Y.B)-((((1-Y.x)*((1/2)*(((1/((1/(1*1))+(Y.alpha*Y.alpha)))*Y.wide)-(1*(Real.arctan ((1*Y.wide)/(1+(Y.alpha*(Y.L*(1*1))))))))))/Y.L)/(Y.e*Y.e)))
def res1 : ℝ := ((Y.J2+(Y.S*(Y.e*Y.e)))-Y.term181)
def term204 : ℝ := ((((Y.W*Y.W)*((Y.W*(Real.arctan ((Y.W*Y.head)/(1+(Y.s*((1/Y.z)*(Y.W*Y.W)))))))-((((Y.W*(Real.arctan ((Y.W*Y.head)/(1+(Y.s*((1/Y.z)*(Y.W*Y.W)))))))+(Y.s*(1/((Y.s*Y.s)+(1/(Y.W*Y.W))))))-((1/Y.z)*(1/((1/(Y.W*Y.W))+((1/Y.z)*(1/Y.z))))))*(1/2))))*(Y.k*(Y.s*Y.k)))+(((1/2)*(((1*(Real.arctan ((1*Y.wide)/(1+(Y.alpha*(Y.L*(1*1)))))))+(Y.alpha*(1/((1/(1*1))+(Y.alpha*Y.alpha)))))-(Y.L*(1/((1/(1*1))+(Y.L*Y.L))))))*((Y.k*Y.k)/Y.L)))
def term209 : ℝ := ((Y.s*((((Y.W*(Real.arctan ((Y.W*Y.head)/(1+(Y.s*((1/Y.z)*(Y.W*Y.W)))))))+(Y.s*(1/((Y.s*Y.s)+(1/(Y.W*Y.W))))))-((1/Y.z)*(1/((1/(Y.W*Y.W))+((1/Y.z)*(1/Y.z))))))*(1/2)))+(((1/2)*(((1*(Real.arctan ((1*Y.wide)/(1+(Y.alpha*(Y.L*(1*1)))))))+(Y.alpha*(1/((1/(1*1))+(Y.alpha*Y.alpha)))))-(Y.L*(1/((1/(1*1))+(Y.L*Y.L))))))*((Y.s*Y.s)/Y.L)))
def term220 : ℝ := ((((Y.w*Y.w)*((Y.w*(Real.arctan ((Y.w*Y.next)/(1+(Y.t*(Y.tau*(Y.w*Y.w)))))))-((1/2)*(((Y.w*(Real.arctan ((Y.w*Y.next)/(1+(Y.t*(Y.tau*(Y.w*Y.w)))))))+(Y.t*(1/((Y.t*Y.t)+(1/(Y.w*Y.w))))))-(Y.tau*(1/((1/(Y.w*Y.w))+(Y.tau*Y.tau))))))))*((Y.y/Y.B)*(Y.y/Y.B)))+(((1/2)*((1/((Y.t*Y.t)+(1/(Y.w*Y.w))))-(1/((1/(Y.w*Y.w))+(Y.tau*Y.tau)))))*(((0-Y.x)/Y.b)*(2*(Y.y/Y.B)))))
def term230 : ℝ := ((((Y.b*Y.b)*((Y.b*(Real.arctan ((Y.b*Y.post)/(1+(Y.beta*(Y.l*(Y.b*Y.b)))))))-((1/2)*(((Y.b*(Real.arctan ((Y.b*Y.post)/(1+(Y.beta*(Y.l*(Y.b*Y.b)))))))+(Y.beta*(1/((Y.beta*Y.beta)+(1/(Y.b*Y.b))))))-(Y.l*(1/((1/(Y.b*Y.b))+(Y.l*Y.l))))))))*((Y.y/Y.B)*(Y.y/Y.B)))+(((1/2)*((1/((Y.beta*Y.beta)+(1/(Y.b*Y.b))))-(1/((1/(Y.b*Y.b))+(Y.l*Y.l)))))*((2*(Y.y/Y.B))*((Y.t*((0-Y.x)/Y.b))/Y.l))))
def term235 : ℝ := ((Y.t*(Y.term220+(((1/2)*(((Y.w*(Real.arctan ((Y.w*Y.next)/(1+(Y.t*(Y.tau*(Y.w*Y.w)))))))+(Y.t*(1/((Y.t*Y.t)+(1/(Y.w*Y.w))))))-(Y.tau*(1/((1/(Y.w*Y.w))+(Y.tau*Y.tau))))))*(((0-Y.x)/Y.b)*((0-Y.x)/Y.b)))))+(Y.l*(Y.term230+(((1/2)*(((Y.b*(Real.arctan ((Y.b*Y.post)/(1+(Y.beta*(Y.l*(Y.b*Y.b)))))))+(Y.beta*(1/((Y.beta*Y.beta)+(1/(Y.b*Y.b))))))-(Y.l*(1/((1/(Y.b*Y.b))+(Y.l*Y.l))))))*(((Y.t*((0-Y.x)/Y.b))/Y.l)*((Y.t*((0-Y.x)/Y.b))/Y.l))))))
def term239 : ℝ := ((Y.t*((Y.w*Y.w)*((Y.w*(Real.arctan ((Y.w*Y.next)/(1+(Y.t*(Y.tau*(Y.w*Y.w)))))))-((1/2)*(((Y.w*(Real.arctan ((Y.w*Y.next)/(1+(Y.t*(Y.tau*(Y.w*Y.w)))))))+(Y.t*(1/((Y.t*Y.t)+(1/(Y.w*Y.w))))))-(Y.tau*(1/((1/(Y.w*Y.w))+(Y.tau*Y.tau)))))))))+(((1/2)*(((Y.b*(Real.arctan ((Y.b*Y.post)/(1+(Y.beta*(Y.l*(Y.b*Y.b)))))))+(Y.beta*(1/((Y.beta*Y.beta)+(1/(Y.b*Y.b))))))-(Y.l*(1/((1/(Y.b*Y.b))+(Y.l*Y.l))))))/Y.l))
def term247 : ℝ := (((1/2)*(((Y.w*(Real.arctan ((Y.w*Y.next)/(1+(Y.t*(Y.tau*(Y.w*Y.w)))))))+(Y.t*(1/((Y.t*Y.t)+(1/(Y.w*Y.w))))))-(Y.tau*(1/((1/(Y.w*Y.w))+(Y.tau*Y.tau))))))+(((1/2)*(((Y.b*(Real.arctan ((Y.b*Y.post)/(1+(Y.beta*(Y.l*(Y.b*Y.b)))))))+(Y.beta*(1/((Y.beta*Y.beta)+(1/(Y.b*Y.b))))))-(Y.l*(1/((1/(Y.b*Y.b))+(Y.l*Y.l))))))*(Y.t/Y.l)))
def term251 : ℝ := (((1/2)*((1/((1/(1*1))+(Y.alpha*Y.alpha)))-(1/((1/(1*1))+(Y.L*Y.L)))))+(Y.s*((Y.W*Y.W)*((Y.W*(Real.arctan ((Y.W*Y.head)/(1+(Y.s*((1/Y.z)*(Y.W*Y.W)))))))-((((Y.W*(Real.arctan ((Y.W*Y.head)/(1+(Y.s*((1/Y.z)*(Y.W*Y.W)))))))+(Y.s*(1/((Y.s*Y.s)+(1/(Y.W*Y.W))))))-((1/Y.z)*(1/((1/(Y.W*Y.W))+((1/Y.z)*(1/Y.z))))))*(1/2))))))
def res2 : ℝ := (((Y.alpha*(Y.L*(Y.y/Y.k)))*((Y.e*Y.e)+Y.R2))-((((Y.s*(Y.y/Y.k))/Y.z)+(((Y.x*Y.o)/Y.t)/Y.C))*((Y.r2-(2*Y.J2))-(Y.C*(Y.e*Y.e)))))
def res3 : ℝ := ((((Y.y/Y.k)*Y.term204)+(((Y.x*Y.o)/Y.t)*Y.term235))-(Y.y*(Y.y*((Y.e*Y.e)*2))))
def res4 : ℝ := ((((Y.y/Y.k)*Y.term209)+((((Y.x*Y.o)/Y.t)*Y.term239)/Y.C))-((((Y.s*(Y.y/Y.k))/Y.z)+(((Y.x*Y.o)/Y.t)/Y.C))*(Y.C*(Y.e*Y.e))))
def res5 : ℝ := (((Y.term251+((Y.x*(((Y.x*Y.o)/Y.t)*Y.term235))/(Y.y*Y.y)))+((Y.x*(((Y.y/Y.B)*(((1/2)*((1/((Y.t*Y.t)+(1/(Y.w*Y.w))))-(1/((1/(Y.w*Y.w))+(Y.tau*Y.tau)))))+((1/2)*((1/((Y.beta*Y.beta)+(1/(Y.b*Y.b))))-(1/((1/(Y.b*Y.b))+(Y.l*Y.l)))))))-((Y.x/Y.b)*Y.term247)))/Y.y))-((Y.e*Y.e)*(Y.x+Y.d)))
def term285 : ℝ := ((((Y.x*Y.o)/Y.t)*((Y.t*(Y.w*(Real.arctan ((Y.w*Y.next)/(1+(Y.t*(Y.tau*(Y.w*Y.w))))))))+(Y.l*(Y.b*(Real.arctan ((Y.b*Y.post)/(1+(Y.beta*(Y.l*(Y.b*Y.b))))))))))+((Y.y/Y.k)*((Y.s*(Y.W*(Real.arctan ((Y.W*Y.head)/(1+(Y.s*((1/Y.z)*(Y.W*Y.W))))))))+(Y.L*(1*(Real.arctan ((1*Y.wide)/(1+(Y.alpha*(Y.L*(1*1)))))))))))
def rate : ℝ := ((Y.term285*(((Y.e*Y.e)+1)*((Y.e*Y.e)+1)))/((((Y.s*(Y.y/Y.k))/Y.z)+(((Y.x*Y.o)/Y.t)/Y.C))*((Y.e*Y.e)*((Y.e*Y.e)+Y.R2))))
def term299 : ℝ := ((((Y.w*Y.w)*((Y.w*(Real.arctan ((Y.w*Y.next)/(1+(Y.t*(Y.tau*(Y.w*Y.w)))))))-((1/2)*(((Y.w*(Real.arctan ((Y.w*Y.next)/(1+(Y.t*(Y.tau*(Y.w*Y.w)))))))+(Y.t*(1/((Y.t*Y.t)+(1/(Y.w*Y.w))))))-(Y.tau*(1/((1/(Y.w*Y.w))+(Y.tau*Y.tau))))))))/Y.B)-(((1/2)*((1/((Y.t*Y.t)+(1/(Y.w*Y.w))))-(1/((1/(Y.w*Y.w))+(Y.tau*Y.tau)))))*(Y.x/(Y.y*Y.b))))
def term307 : ℝ := (((Y.t*Y.term299)+(((1/2)*((1/((Y.beta*Y.beta)+(1/(Y.b*Y.b))))-(1/((1/(Y.b*Y.b))+(Y.l*Y.l)))))/Y.B))-(((1/2)*(((Y.b*(Real.arctan ((Y.b*Y.post)/(1+(Y.beta*(Y.l*(Y.b*Y.b)))))))+(Y.beta*(1/((Y.beta*Y.beta)+(1/(Y.b*Y.b))))))-(Y.l*(1/((1/(Y.b*Y.b))+(Y.l*Y.l))))))*((Y.x*Y.t)/(Y.l*(Y.y*Y.b)))))
def term312 : ℝ := ((((((Y.x*Y.o)/Y.t)/Y.C)*Y.term307)+(((Y.s*(Y.y/Y.k))/Y.z)*(((((1/2)*((1/((Y.t*Y.t)+(1/(Y.w*Y.w))))-(1/((1/(Y.w*Y.w))+(Y.tau*Y.tau)))))+((1/2)*((1/((Y.beta*Y.beta)+(1/(Y.b*Y.b))))-(1/((1/(Y.b*Y.b))+(Y.l*Y.l))))))/Y.B)-(Y.term247*(Y.x/(Y.y*Y.b))))))/((Y.e*Y.e)*(((Y.s*(Y.y/Y.k))/Y.z)+(((Y.x*Y.o)/Y.t)/Y.C))))
def sep : ℝ := (Y.d-Y.term312)
def notX : ℝ := (Y.B-Y.x)
def oneB : ℝ := (1-Y.B)
def narrow : ℝ := (Y.alpha-Y.L)
def score : ℝ := ((Y.alpha*(Y.L*(Y.y/Y.k)))/(((Y.s*(Y.y/Y.k))/Y.z)+(((Y.x*Y.o)/Y.t)/Y.C)))
def R : ℝ := (Real.sqrt Y.R2)
def endGuard : ℝ := (((1/Y.B)-1)-(Y.alpha*Y.alpha))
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
lemma eq5 : (atE v s).res5=0 := by
  exact Follows.entry H (5 : Fin cfg.n)
lemma x_pos : Test.fact (fun t => (atE v t).x) s .pos := by
  exact Follows.verdict H (e:=obs 0) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=0) (by decide))
lemma B_pos : Test.fact (fun t => (atE v t).B) s .pos := by
  exact Follows.verdict H (e:=obs 1) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=1) (by decide))
lemma C_pos : Test.fact (fun t => (atE v t).C) s .pos := by
  exact Follows.verdict H (e:=obs 2) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=2) (by decide))
lemma S_pos : Test.fact (fun t => (atE v t).S) s .pos := by
  exact Follows.verdict H (e:=obs 3) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=3) (by decide))
lemma beta_pos : Test.fact (fun t => (atE v t).beta) s .pos := by
  exact Follows.verdict H (e:=obs 4) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=4) (by decide))
lemma alpha_pos : Test.fact (fun t => (atE v t).alpha) s .pos := by
  exact Follows.verdict H (e:=obs 5) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=5) (by decide))
lemma notX_pos : Test.fact (fun t => (atE v t).notX) s .pos := by
  exact Follows.verdict H (e:=obs 6) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=6) (by decide))
lemma oneB_pos : Test.fact (fun t => (atE v t).oneB) s .pos := by
  exact Follows.verdict H (e:=obs 7) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=7) (by decide))
lemma t_pos : Test.fact (fun t => (atE v t).t) s .pos := by
  exact Follows.verdict H (e:=obs 8) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=8) (by decide))
lemma next_pos : Test.fact (fun t => (atE v t).next) s .pos := by
  exact Follows.verdict H (e:=obs 9) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=9) (by decide))
lemma head_pos : Test.fact (fun t => (atE v t).head) s .pos := by
  exact Follows.verdict H (e:=obs 10) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=10) (by decide))
lemma d_pos : Test.fact (fun t => (atE v t).d) s .pos := by
  exact Follows.verdict H (e:=obs 11) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=11) (by decide))
lemma rate_pos : Test.fact (fun t => (atE v t).rate) s .pos := by
  exact Follows.verdict H (e:=obs 12) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=12) (by decide))
lemma wide_pos : Test.fact (fun t => (atE v t).wide) s .pos := by
  exact Follows.verdict H (e:=obs 13) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=13) (by decide))
lemma post_pos : Test.fact (fun t => (atE v t).post) s .pos := by
  exact Follows.verdict H (e:=obs 14) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=14) (by decide))
lemma end_pos : Test.fact (fun t => (atE v t).endGuard) s .pos := by
  exact Follows.verdict H (e:=obs 15) (k:=.pos) (by
    exact List.getElem_mem (l:=tests) (n:=15) (by decide))
lemma rate_down : Test.fact (fun t => (atE v t).rate) s .down := by
  exact Follows.verdict H (e:=obs 16) (k:=.down) (by
    exact List.getElem_mem (l:=tests) (n:=16) (by decide))
lemma s_crosses : Test.fact (fun t => (atE v t).s) s .crosses := by
  exact Follows.verdict H (e:=obs 17) (k:=.crosses) (by
    exact List.getElem_mem (l:=tests) (n:=17) (by decide))
lemma sep_crosses : Test.fact (fun t => (atE v t).sep) s .crosses := by
  exact Follows.verdict H (e:=obs 18) (k:=.crosses) (by
    exact List.getElem_mem (l:=tests) (n:=18) (by decide))
end Runs
end
end PL01.Family.TwoQuery.Slate.Alpha
