import Papers.FiniteOrder
/-! Two and three seeds in Paper VI. Work in physical units. The gap and the fees
are multiplied by δ² relative to the scaled quantities of the manuscript. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Seeds
open Oracle

structure Plan where
  a : ℝ
  W : ℝ
  t : ℝ
  D : ℝ
  u : ℝ
  v : ℝ
  h : ℝ
  r : ℝ
  b : ℝ
  d : ℝ
  dm : ℝ
  π' : ℝ
  L : ℝ
  m : ℝ
  s : ℝ
  M : ℝ
  k : ℝ
  step : ℝ
  cost : ℝ

namespace Plan
variable (q : Plan)
def β := q.L*q.m
def b₀ := q.b-q.s*q.π'
def bf := q.b+q.s*(1-q.π')
def c₀ := 1+q.h+q.r+q.s*q.π'
def c₁ := 1+q.h+q.r-q.s*(1-q.π')
def w := q.π'*(1-q.π')
def μ := 1+q.t*q.u
def sigma := q.u+q.v+q.a
def ω := q.sigma-q.M
def γ := q.μ-q.t*q.ω
def mix (x y z : E) := (1-q.π') • x+(q.π'-q.β) • y+q.β • z
def mean (x y z : ℝ) := (1-q.π')*x+(q.π'-q.β)*y+q.β*z
def rest (x y : ℝ) := (1-q.L)*x+q.L*y
def siteB (A : E) := (1+q.h) • A
def siteT (A : E) := (1+q.d) • A
def siteR (A : E) := (1+q.a) • A
def left (A B : E) := q.c₀ • A+q.b₀ • B
def right (A B : E) := q.c₁ • A+q.bf • B
def Z (A B C P H : E) := q.u • A+q.v • B+q.a • C+q.M • P+q.β • H
def dues (A B C P H : E) (l j e : ℝ) :=
  q.u*(-l+⟪A-B,B+q.dm • A+(P+q.L • H)⟫)+
  q.a*(j+⟪B-C,(q.h-q.dm) • A-(P+q.L • H)⟫)+q.ω*e
def diff (A B P : E) := q.bf • P-q.s • (A-B)
def variance (A B P H : E) :=
  q.w/2*‖q.diff A B P‖^2+q.β*(1-q.π')*q.bf*⟪q.diff A B P,H⟫+
    q.β*(1-q.β)/2*q.bf^2*‖H‖^2
def price (A B C P H : E) (l j : ℝ) :=
  ⟪A,A⟫/2+⟪B,B⟫+q.h*⟪A,B⟫+l+j+⟪C,C⟫/2+q.r*⟪A,C⟫+
    (q.b-1)*⟪B,C⟫+q.bf*(q.π'*⟪C,P⟫+q.β*⟪C,H⟫)-q.variance A B P H
end Plan

structure Good (q : Plan) : Prop where
  a : q.a ∈ Icc 0.70710 0.70711
  t : q.t ∈ Ioc 0 0.0004
  hp : 0 < q.D
  u : 0 ≤ q.u
  ω : 0 ≤ q.v-q.M
  M : q.β ≤ q.M
  k : 0 ≤ q.k
  m : 0 ≤ q.m
  L : q.L ∈ Icc 0 1
  π' : q.π' ∈ Icc 0.29289 0.29304
  β : q.β ≤ q.π'
  h : q.h ∈ Icc 1 1.415
  d : q.d ∈ Icc 0 q.a
  b₀ : q.b₀ ∈ Icc 2 2.415
  bf : q.bf ∈ Icc 2 2.415
  c₀ : q.c₀-(1+q.h) ∈ Icc 0 1.001
  c₁ : 1+q.a ≤ q.c₁
  c₂ : q.c₁-(1+q.d) ≤ 1.709
  step : q.step ∈ Icc 0 1
  credit : q.k*q.D=q.t*q.sigma*(1-(1-q.step)^2)-q.t^2/4*(2*q.step^2/q.D)
  dm : q.dm=q.d+q.L*(q.a-q.d)
  μ : 0 ≤ q.μ
  cost : 0 ≤ q.cost
  middle : 0 ≤ 1-q.t*q.a

structure Run (q : Plan) (F : Smooth E) (A B P H U V X : E) : Prop where
  a : negGrad F 0=A
  b : negGrad F (q.siteB A)=B
  t : negGrad F (q.siteT A)=B+P
  r : negGrad F (q.siteR A)=B+(P+H)
  u : negGrad F (q.left A B)=U
  v : negGrad F (q.right A (B+P))=V
  x : negGrad F (q.right A (B+(P+H)))=X

variable {q : Plan} {F : Smooth E} {A B P H C U V X : E}

lemma Good.ap (g : Good q) : 0 ≤ q.a := by linarith only [g.a.1]
lemma Good.βp (g : Good q) : 0 ≤ q.β := mul_nonneg g.L.1 g.m
lemma Good.wp (g : Good q) : 0 ≤ q.w := mul_nonneg (by linarith only [g.π'.1])
  (by linarith only [g.π'.2])
lemma Good.weights (g : Good q) :
    0 ≤ 1-q.π' ∧ 0 ≤ q.π'-q.β ∧ 0 ≤ q.β ∧ q.β ≤ 1 :=
  ⟨by linarith only [g.π'.2],sub_nonneg.mpr g.β,g.βp,by linarith only [g.π'.2,g.β]⟩
lemma Good.om (g : Good q) : 0 ≤ q.ω := by
  unfold Plan.ω Plan.sigma
  linarith only [g.u,g.ω,g.ap]

end Coin.Seeds
end PL01.Family
