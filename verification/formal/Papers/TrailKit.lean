import Papers.TrailFar
import Papers.SeedRisk
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Trails

open Seeds
structure Warp where
  a : ℝ
  η : ℝ
  d : ℝ
  loss : ℝ
namespace Warp
variable (w : Warp)
def c₀ := √(w.a*w.d/W w.a)
def c := w.c₀-w.loss*w.η
def ρ := 1/(1+2*w.c*w.η^2)
def m := 2*W w.a*w.ρ
def x := w.m/w.a
def R := w.d*w.η
def τ := w.c*w.η^2
def ell₂ := w.d^2/(4*w.m)
def H₂ := w.d-w.η*w.ell₂
def N₂ := w.H₂^2/(w.m-w.η*w.H₂)
end Warp

structure Kit where
  w : Warp
  ell : ℝ
  Y : ℝ
  N : ℝ
namespace Kit
variable (z : Kit)
def g := z.ell*z.w.η^2
def b := z.w.η^2*z.N
def h := z.w.d-z.w.η*z.Y
def H := z.w.η*z.h
def D := (z.w.a*z.h-z.w.η*z.N)/z.w.m
def Q := (z.w.a*z.h^2+z.w.η^2*z.N^2)/z.w.m
def lo := level (z.w.η^3) (star z.w.x z.w.m z.g)
def dur := z.w.η^2*√(2*z.D)
def T := z.D+z.Q/(2*z.lo*z.D)
def price := z.w.x+z.w.m+z.g
def coeff := 4*W z.w.a^2*z.w.c*z.w.ρ-z.ell
def margin :=
  2*z.w.c₀^2*z.w.c*z.w.η-2*(z.w.a*z.Y+z.N)/z.w.m+
  2*z.w.c₀*z.w.loss-z.w.loss^2*z.w.η-z.w.η*z.T*(2*z.w.c+z.w.η^2*z.T)

structure Safe : Prop where
  a : 0 < z.w.a
  sq : z.w.a^2=1/2
  η : 0 < z.w.η
  dir : 0 < z.w.d
  c : 0 < z.w.c
  ell : 0 < z.ell
  N : 0 < z.N
  h : 0 < z.h
  D : 0 < z.D
  lo : 0 < z.lo
  dur : z.dur < 1
  side : z.dur*z.h ≤ 2*z.lo*z.D
  speed : 0 < z.margin
end Kit

def forTwo (a K η : ℝ) : Warp := ⟨a,η,4*a*W a*K,8⟩
def shortKit (a K η : ℝ) : Kit :=
  let w := forTwo a K η
  ⟨w,w.ell₂,w.ell₂,w.N₂⟩

namespace Warp
variable (w : Warp)
def bb := 2*W w.a-7*w.a*(1/4)/4
def cc := 2*W w.a/w.a
def last := 3*w.a/2
structure Short : Prop where
  a : 1/4 < w.x
  y : 1/4 < w.bb
  det : 0 < w.x*w.bb-(1/4)^2
  energy : 0 ≤ 1-w.η^3*(w.x/2+w.bb+w.last*(1/4))
  speed : (w.x+w.bb-2*(1/4))/(w.x*w.bb-(1/4)^2)+1/w.cc ≤ 1/2
  price : w.x/2+w.bb+w.last*(1/4)+w.cc/2 ≤ w.x+w.m+w.ell₂*w.η^2
  long : w.R < w.m
  cover : w.m+w.R ≤ w.last*w.x
end Warp

end PL01.Family.Coin.Trails
