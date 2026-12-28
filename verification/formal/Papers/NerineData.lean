import Papers.NerineGrid
import Papers.SeedBalance
import Papers.SeedFees
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Seeds.Interval
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Oracle
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n i : ℕ} {q : Plan}

structure Ready (q : Plan) : Prop where
  a : q.a ∈ Icc 0.7 0.71
  W : 0 ≤ q.W
  t : 0 < q.t
  hp : 0 < q.D
  u : 0 ≤ q.u
  ω : 0 ≤ q.v-q.M
  M : q.β ≤ q.M
  k : 0 ≤ q.k
  kmax : q.k ≤ 2*q.W^2
  m : 0 ≤ q.m
  L : q.L ∈ Icc 0 1
  π' : q.π' ∈ Icc 0.29 0.31
  β : q.β ≤ q.π'
  h : q.h ∈ Icc 1 1.5
  d : q.d ∈ Icc 0 q.a
  width : diam q ≤ 0.1
  b₀ : q.b₀ ∈ Icc 2 2.5
  bf : q.bf ∈ Icc 2 2.5
  c₀ : q.c₀-(1+q.h) ∈ Icc 0 1.5
  c₁ : q.c₁-(1+q.d) ∈ Icc 0 2
  step : q.step ∈ Icc 0 1
  credit : q.k*q.D=q.t*q.sigma*(1-(1-q.step)^2)-q.t^2/4*(2*q.step^2/q.D)
  dm : q.dm=q.d+q.L*(q.a-q.d)
  μ : 0 ≤ q.μ
  middle : 0 ≤ 1-q.t*q.a
  γ : q.L ≤ q.γ
  balance : Balanced q (q.W/8)

variable {q : Plan}
lemma Ready.ap (g : Ready q) : 0 ≤ q.a := by linarith only [g.a.1]
lemma Ready.βp (g : Ready q) : 0 ≤ q.β := mul_nonneg g.L.1 g.m
lemma Ready.wp (g : Ready q) : 0 ≤ q.w := mul_nonneg (by linarith only [g.π'.1])
  (by linarith only [g.π'.2])
lemma Ready.weights (g : Ready q) :
    0 ≤ 1-q.π' ∧ 0 ≤ q.π'-q.β ∧ 0 ≤ q.β ∧ q.β ≤ 1 :=
  ⟨by linarith only [g.π'.2],sub_nonneg.mpr g.β,g.βp,by linarith only [g.π'.2,g.β]⟩
lemma Ready.om (g : Ready q) : 0 ≤ q.ω := by
  unfold Plan.ω Plan.sigma
  linarith only [g.u,g.ω,g.ap]


lemma Ready.diam (g : Ready q) : 0 ≤ diam q := by
  unfold Interval.diam
  linarith only [g.d.2]

lemma Ready.inc (g : Ready q) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    inc q s ∈ Icc (0:ℝ) 1 := by
  unfold Interval.inc
  exact ⟨add_nonneg g.d.1 (mul_nonneg g.diam hs.1),
    by linarith only [mul_le_of_le_one_right g.diam hs.2,g.d.2,g.a.2,g.width]⟩

variable [CompleteSpace E] {F : Smooth E} {A B P H C U V X : E}

def shift (q : Plan) (F : Smooth E) (A : E) (s : ℝ) :=
  negGrad F (point q A s)-negGrad F (q.siteT A)
def shifts (q : Plan) (F : Smooth E) (A : E) (n : ℕ) (i : ℕ) := shift q F A (center n i)

structure Sample (q : Plan) (F : Smooth E) (n : ℕ) (A B P H U V X : E) : Prop where
  pos : 0 < n
  a : negGrad F 0=A
  b : negGrad F (q.siteB A)=B
  t : negGrad F (q.siteT A)=B+P
  avg : Interval.avg n (shifts q F A n)=H
  u : negGrad F (q.left A B)=U
  v : negGrad F (q.right A (B+P))=V
  x : negGrad F (q.right A (B+(P+H)))=X

end PL01.Family.Coin.Seeds.Interval
