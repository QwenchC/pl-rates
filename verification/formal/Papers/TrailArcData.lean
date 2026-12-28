import Papers.TrailMargin
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc
open Seeds

structure Data where
  a : ℝ
  m : ℝ
  x : ℝ
  g : ℝ
  R : ℝ
  H : ℝ
  b : ℝ

namespace Data
variable (q : Data)
def α := q.a/4
def κ := 1/(2*W q.a)
def ρ := q.m*q.κ
def loss (s : ℝ) := s+q.α*s^2
def frac (s : ℝ) := 1-q.loss s/q.m
def cap := (1/4)*(1+2*q.R^2/q.x)/q.frac q.R
def Q := q.cap^2/q.m+4/q.x
def fc := 1-q.cap*q.R^2*(1+q.α*q.R)/q.m-W q.a*q.κ*q.R
def low := q.m-q.cap*q.R^2
def nw := q.α/q.m
def ww := (1/4)^2/q.x+q.α^2/q.m
def bound := q.ρ*q.R-q.g-(1-q.fc)*q.R-2*q.m*q.R^2*(q.nw+q.R*q.ww)
def offset := 1+(1+q.κ*q.R)*q.a
def cost := q.x+q.m+q.g
def base := star q.x q.m q.g
structure Bounds : Prop where
  delta : 0 < q.frac q.R
  top : q.cap < W q.a/4
  bottom : -2 < 1/4-W q.a/4-q.R^2*q.Q/2
  positive : q.a*q.R*q.Q/2 < (1+q.a)*(1/4)/q.m
  ratio : 2*q.R^2 < q.x
  cover : 0 < q.fc
  low₁ : q.R < q.low
  low₂ : 2*q.m*q.α*q.R < q.low
structure Good : Prop extends q.Bounds where
  a : 0 < q.a
  sq : q.a^2=1/2
  m : 0 < q.m
  x : 0 < q.x
  rel : q.a*q.x=q.m
  g : 0 < q.g
  R : 0 < q.R
  H : 0 < q.H
  b : 0 < q.b
  rho : q.ρ ≤ 1
  alloc : q.g=q.κ*q.R^2/(2*(1+q.a))
  level : q.H=q.bound
  mass : q.b*q.frac q.R=q.H*(q.R/q.m+(1/4)*q.R^2/q.x)
end Data

def forThree (a K η : ℝ) : Warp := ⟨a,η,W a^2*K,40⟩
def skeleton (w : Warp) (g H b : ℝ) : Data := ⟨w.a,w.m,w.x,g,w.R,H,b⟩
def ref (w : Warp) := skeleton w 0 0 0
def ell (w : Warp) := (ref w).κ*w.d^2/(2*(1+w.a))
def pay (w : Warp) :=
  let q := ref w
  2*w.c*w.η*w.ρ*w.d+ell w+
    w.d^2*(q.cap*w.R*(1+q.α*w.R)/w.m+W w.a*q.κ)+
    2*w.m*w.d^2*(q.nw+w.R*q.ww)
def fin (w : Warp) :=
  (w.d-w.η*pay w)*(w.d/w.m+(1/4)*w.η*w.d^2/w.x)/(ref w).frac w.R
def setKit (w : Warp) : Kit := ⟨w,ell w,pay w,fin w⟩
def longKit (a K η : ℝ) := setKit (forThree a K η)
def setup (w : Warp) := skeleton w (setKit w).g (setKit w).H (setKit w).b

end Arc

end Coin.Trails
end PL01.Family
