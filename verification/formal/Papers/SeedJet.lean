import Papers.SeedPolicy
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Seeds
variable {q : Plan} {c : Core} {G : ℝ}

structure Jet where
  J : ℝ
  M₁ : ℝ
  d₁ : ℝ
  s₁ : ℝ
  y₁ : ℝ
  b₁ : ℝ
  b₂ : ℝ
  m₁ : ℝ
  p₁ : ℝ
  w₀ : ℝ
  w₁ : ℝ
  u₁ : ℝ
  u₂ : ℝ
  v₁ : ℝ
  v₂ : ℝ

structure Scales (q : Plan) (c : Core) (G : ℝ) (j : Jet) : Prop where
  D : q.D=q.t^3*j.J
  s : q.s=q.t*j.s₁
  d : q.d=q.a+q.t*j.d₁
  M : q.M=1/2+q.t*j.M₁
  u : q.u=q.a+q.t*j.u₁
  u₁ : j.u₁= -q.a/2+q.t*j.u₂
  v : q.v=1+q.t*j.v₁
  v₁ : j.v₁=q.a/2+q.t*j.v₂
  β : q.β=q.t*j.m₁
  prob : q.π'=1-q.a+q.t*j.p₁
  b : q.bf=q.W+q.t*j.b₁
  b₁ : j.b₁=j.y₁+q.t*j.b₂
  w : q.w=j.w₀+q.t*j.w₁
  aa : c.aa=q.t^2*(G-j.w₀*j.s₁^2/2)
  ap : c.ap=q.t*(q.a/2-2*j.M₁*q.a+j.d₁+q.a^2+j.w₀*q.W*j.s₁-q.a)
  bp : c.bp=q.t*(-q.a/2-2*j.M₁+3*q.a-j.w₀*q.W*j.s₁)
  cp₀ : (1-q.a)*q.W-q.a=0
  cp₁ : (1-q.a)*j.y₁+j.p₁*q.W-2*j.M₁*q.a-q.a=0
  ah : c.ah=q.t*(-2*j.m₁*q.a-q.L*q.a)
  bh : -2*j.m₁+2*q.L*q.a=0
  ch : j.m₁*q.W-2*j.m₁*q.a-q.L*q.a=0
  pp : 1-1/4-j.w₀/2*q.W^2=(1-q.a)/2

namespace Jet
variable (j : Jet) (q : Plan)
def cross := j.s₁*(j.w₁*q.bf+j.w₀*j.b₁)
def aa := -j.w₁*j.s₁^2/2
def ap := -j.u₂-2*j.M₁*j.u₁+q.a*j.u₁+j.d₁*q.u+j.cross q-j.u₁
def bp := -j.v₂-2*j.M₁*j.v₁+2*j.u₁-j.cross q
def cp := (1-q.a)*j.b₂+j.p₁*j.b₁
def ah := -2*j.m₁*j.u₁-q.L*j.u₁+j.m₁*(1-q.π')*q.bf*j.s₁
def bh := -2*j.m₁*j.v₁+q.L*j.u₁-j.m₁*(1-q.π')*q.bf*j.s₁
def ch := j.m₁*j.b₁
def ph := 2*q.M*j.m₁+j.m₁*(1-q.π')*q.bf^2
def hh := q.t*j.m₁^2+j.m₁*(1-q.β)/2*q.bf^2
def pp := q.u-j.M₁*(q.M+1/2)-(j.w₁*q.bf^2+j.w₀*j.b₁*(q.bf+q.W))/2
def f₀ := |j.aa| *2.415^2+weight (j.ah q) (j.bh q) j.ch*(-j.d₁)+
  |j.hh q| *(-j.d₁)^2+(q.L*q.ω+(1-q.L)*q.β+q.L*(q.M-q.β))*(-j.d₁)^2/4+q.k*j.J*2.208
def f₁ := weight (j.ap q) (j.bp q) (j.cp q)+|j.ph q| *(-j.d₁)+q.L*q.ω*(-j.d₁)
def f₂ := |j.pp q|
end Jet

end PL01.Family.Coin.Seeds
