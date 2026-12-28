import Papers.ActionStraight
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

/- Position modes s,t with corresponding derivative modes x,y. K is the
integrating factor, I a primitive of Kl, and box a primitive of -Kust. -/
structure Modes where
  s : ℝ → ℝ
  t : ℝ → ℝ
  x : ℝ → ℝ
  y : ℝ → ℝ
  K : ℝ → ℝ
  l : ℝ → ℝ
  u : ℝ → ℝ
  I : ℝ → ℝ
  box : ℝ → ℝ

structure Ledger where
  M : ℝ → ℝ
  G : ℝ → ℝ
  J : ℝ → ℝ
  D : ℝ → ℝ
  R : ℝ → ℝ
  W : ℝ → ℝ
  T : ℝ → ℝ

namespace Modes
variable (P : Modes) (A : Ledger)
def ds (t : ℝ) := P.u t*P.s t+P.l t*P.x t
def dt (t : ℝ) := P.u t*P.t t+P.l t*P.y t
def w (t : ℝ) := P.K t*P.u t
def X (t : ℝ) := P.K t*P.x t
def Y (t : ℝ) := P.K t*P.y t

structure At (p ℓ c C t : ℝ) : Prop where
  cp : 0<c
  pos : 0<P.s t
  gap : c*P.t t<P.s t
  room : P.t t<1
  pu : 0≤P.u t
  pl : 0<P.l t
  pk : 0<P.K t
  cl : ContinuousAt P.l t
  cu : ContinuousAt P.u t
  dk : HasDerivAt P.K (-(p*P.l t+P.u t)*P.K t) t
  ds : HasDerivAt P.s (P.ds t) t
  dt : HasDerivAt P.t (P.dt t) t
  dx : HasDerivAt P.X (P.w t*P.s t-P.u t*P.X t) t
  dy : HasDerivAt P.Y (ℓ*P.w t*P.t t-P.u t*P.Y t) t
  di : HasDerivAt P.I (P.K t*P.l t) t
  db : HasDerivAt P.box (-P.w t*P.s t*P.t t) t
  finite : P.l t*c ≤ C*P.s t
  rise : P.ds t ≤ (P.u t+ℓ*P.l t)*P.s t+C*P.s t

structure Signs (ℓ c t : ℝ) : Prop where
  j : 0≤A.J t
  g : 0≤A.G t
  d : 0≤A.D t
  price : (1-P.t t)*A.J t=A.M t*P.dt t-P.w t*P.t t
  rev : (c-P.s t)*A.G t=P.w t*P.s t-A.M t*P.ds t+P.s t*A.D t
  cost : HasDerivAt A.M (A.J t-A.G t-A.D t-P.w t) t
  ps : (P.K t*P.s t^2/((1-ℓ)*P.l t))*
    (A.G t+A.J t-P.t t/(1-P.t t)*A.D t)≥A.M t^2*P.s t^2

structure Totals (t : ℝ) : Prop where
  dg : HasDerivAt A.R (A.G t) t
  dj : HasDerivAt A.W (A.J t) t
  dt : HasDerivAt A.T (P.t t*A.G t) t

def fee (ℓ t : ℝ) := (1-ℓ)*A.M t
def adj (ℓ c t : ℝ) :=
  (P.X t-c*P.Y t+fee A ℓ t*c*(1-P.t t))/(P.s t-c*P.t t)
def second (ℓ c t : ℝ) := (P.adj A ℓ c t-fee A ℓ t)*P.t t-P.Y t
def first (ℓ c t : ℝ) := P.second A ℓ c t+fee A ℓ t
def state (ℓ c t : ℝ) : State :=
  ⟨P.adj A ℓ c t,fee A ℓ t,P.first A ℓ c t,P.second A ℓ c t,
    P.s t/c,P.t t,P.I t,A.R t,A.W t,A.T t⟩
def charge (ℓ t : ℝ) : Weights :=
  ⟨1-ℓ,P.u t,P.l t/P.K t,P.w t,(1-ℓ)*A.G t,(1-ℓ)*A.J t,(1-ℓ)*A.D t⟩
def diff (ℓ c t : ℝ) : State :=
  ⟨deriv (P.adj A ℓ c) t,(1-ℓ)*(A.J t-A.G t-A.D t-P.w t),
    deriv (P.first A ℓ c) t,deriv (P.second A ℓ c) t,P.ds t/c,P.dt t,P.K t*P.l t,
    A.G t,A.J t,P.t t*A.G t⟩
end Modes
end PL01.Family.PG.Action
