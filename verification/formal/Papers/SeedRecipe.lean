import Papers.SeedScaled
import Papers.EncloseRoot
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Seeds
variable {q : Plan} {c : Core} {G : ℝ}

structure Recipe where
  a : ℝ
  K : ℝ
  η : ℝ
  G : ℝ
  L : ℝ
  m : ℝ
  i : ℝ
  p : ℝ
  width : ℝ
  μ : ℝ
  R : ℝ

def W (a : ℝ) := 1+2*a
def bi (a K η : ℝ) : Recipe := ⟨a,K,η,3/8,0,0,a/2,1-a,a,1,12⟩
def tri (a K η : ℝ) : Recipe :=
  ⟨a,K,η,W a/8,1-a,a,a-1/4,a/2,a*W a/2,a*W a/2,32⟩
namespace Recipe
variable (z : Recipe)
def t := z.K*z.η
def p' := 1-z.a+z.t*z.p
def d := z.a-z.t*z.width
def dm := z.a*(1-z.t*z.μ)
def M := 1/2+z.t*z.i
def s := z.t*(W z.a*z.a)
def rawU := z.a^2-z.G*z.t^2
def U := (√(z.t^2*z.dm^2+4*z.rawU)-z.t*z.dm)/2
def rawV := 1+z.t*z.U-z.G*z.t^2
def V := √z.rawV
def den₀ := z.U+z.a-z.a*z.t/2+z.t*z.dm
def den₁ := z.V+1+z.t*z.a/2
def U₂ := (z.a^2*(z.μ+1/4-z.t*z.μ/2)-z.G)/z.den₀
def V₂ := (-z.a/2-z.G-z.a^2/4+z.t*z.U₂)/z.den₁
def U₁ := -z.a/2+z.t*z.U₂
def V₁ := z.a/2+z.t*z.V₂
def h := (2*z.U*z.V+z.t*(z.U*(1-z.dm)-z.a*z.dm)-2*z.G*z.t^2)/(1-z.t*z.a)
def r := 2*z.a*z.U-z.t*z.a*(z.h-z.dm)
def b := 1+2*z.a*z.V
def step := 2*W z.a*z.η^2/z.K
def k := 2*W z.a*(2-z.step)*(z.U+z.V+z.a)-2*W z.a^2
def k₂ := -4*W z.a*(z.U₂+z.V₂)*z.K^2+4*W z.a^2*(z.U+z.V+z.a)/z.K
def w₁ := (z.a-(1-z.a))*z.p-z.t*z.p^2
def b₂ := 2*z.a*z.V₂-W z.a*z.a*z.p
def base := 1/2+z.a^2*W z.a
def b₁ := z.base+z.t*z.b₂
def data : Jet := ⟨1/z.K^3,z.i,-z.width,W z.a*z.a,z.base,z.b₁,z.b₂,z.L*z.m,z.p,
    z.a*(1-z.a),z.w₁,z.U₁,z.U₂,z.V₁,z.V₂⟩
def plan : Plan :=
  ⟨z.a,W z.a,z.t,z.η^3,z.U,z.V,z.h,z.r,z.b,z.d,z.dm,z.p',z.L,z.t*z.m,z.s,z.M,
    z.k,z.step,z.t^3*z.R⟩
def top := (z.k₂+2*W z.a^2*(2*z.R*z.K^3)*z.η)/(1+2*z.t^3*z.R)

structure Safe : Prop where
  a : z.a^2=1/2
  K : 0 < z.K
  η : 0 < z.η
  up : 0 < z.rawU
  vp : 0 < z.rawV
  den₀ : 0 < z.den₀
  den₁ : 0 < z.den₁
  mid : 0 < 1-z.t*z.a

structure Bounds : Prop where
  a : z.a ∈ Icc 0.70710 0.70711
  t : z.t ≤ 0.0004
  u : 0 ≤ z.U
  ω : 0 ≤ z.V-z.M
  M : z.plan.β ≤ z.M
  k : 0 ≤ z.k
  m : 0 ≤ z.t*z.m
  L : z.L ∈ Icc 0 1
  p : z.p' ∈ Icc 0.29289 0.29304
  β : z.plan.β ≤ z.p'
  h : z.h ∈ Icc 1 1.415
  d : 0 ≤ z.d
  width : 0 ≤ z.width
  b₀ : z.plan.b₀ ∈ Icc 2 2.415
  bf : z.plan.bf ∈ Icc 2 2.415
  c₀ : z.plan.c₀-(1+z.h) ∈ Icc 0 1.001
  c₁ : 1+z.a ≤ z.plan.c₁
  c₂ : z.plan.c₁-(1+z.d) ≤ 1.709
  step : z.step ∈ Icc 0 1
  R : 0 ≤ z.R
end Recipe

end PL01.Family.Coin.Seeds
