import Papers.TrailArcSharp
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

namespace Arc.Shield
open Seeds

def extra (w : Warp) : Kit := ⟨w,ell w+20*w.η,pay w+100*w.η,fin w⟩
def tight (a K η : ℝ) := extra (forThree a K η)
def Hmin (q : Data) (ε : ℝ) := q.H-100*ε
def startE (q : Data) (ε : ℝ) := level ε (q.base-20*ε)
structure Container (q : Data) (ε : ℝ) : Prop where
  ep : 0 < ε
  es : ε ≤ 1/1000
  m : q.m ∈ Icc 4 5
  x : q.x ∈ Icc 6 7
  g : q.g ≤ 1
  r : q.R ≤ 1/100
  W : Seeds.W q.a ≤ 3
  α : q.α ≤ 1
  κ : q.κ ∈ Icc (1/10) 1
  cap : q.cap ≤ 1
  energy : 1/2 ≤ startE q ε
structure Policy (q : Data) (ε ω : ℝ) : Prop extends Container q ε where
  good : q.Good
  pos : 0 < ω
  hp : 0 < Hmin q ε
  wave : ∃ d τ, Wave ε d (startE q ε) τ
    (Hmin q ε/q.x-q.b/q.m) ((Hmin q ε)^2/q.x+q.b^2/q.m) (Hmin q ε) ∧
    2/q.x+1/q.m+ω^2 ≤ 1/2+τ

end Arc.Shield

end Coin.Trails
end PL01.Family
