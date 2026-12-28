import Papers.ShieldArena
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Trails.Arc.Shield
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open Seeds
variable {q : Data} {s u y i j b x k c ε ω L R p ξ : ℝ}

/-! The PL ratio ε and the perturbation ξ are independent here. This allows
the slack in the lower bound to tend to zero at a fixed problem parameter. -/

def firstLevel (q : Data) (ε ξ : ℝ) := level ε (q.base-20*ξ)

structure Permit (q : Data) (ε ξ ω : ℝ) : Prop where
  ep : 0 < ε
  es : ε ≤ 1/1000
  xp : 0 < ξ
  xs : ξ ≤ 1/1000
  m : q.m ∈ Icc 4 5
  wide : 4.7 ≤ q.m
  x : q.x ∈ Icc 6 7
  g : q.g ≤ 1
  r : q.R ≤ 0.14
  W : W q.a ≤ 3
  α : q.α ≤ 1
  κ : q.κ ∈ Icc (1/10) 1
  cap : q.cap ≤ 1
  energy : 1/2 ≤ firstLevel q ε ξ
  good : q.Good
  pos : 0 < ω
  hp : 0 < Hmin q ξ
  wave : ∃ d τ, Wave ε d (firstLevel q ε ξ) τ
    (Hmin q ξ/q.x-q.b/q.m) ((Hmin q ξ)^2/q.x+q.b^2/q.m) (Hmin q ξ) ∧
    2/q.x+1/q.m+ω^2 ≤ 1/2+τ

end PL01.Family.Coin.Trails.Arc.Shield
