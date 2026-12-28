import Papers.MapleTravel
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}

/- Ordering of operations in the second-query certificates. -/
namespace Raw
variable (Y : Alpha.Data)
def a := Y.e*Y.e
def R2 := Y.r2+2*a Y*Y.S
def alpha := √(1/R2 Y-1)
def loss := compressedSag Y.b Y.l Y.beta/Y.l
def q := Y.r2*(1/2)-loss Y
def pair (b h k : ℝ) :=
  (1/(1/(b*b)+k*k)-1/(1/(b*b)+h*h))*(1/2)
end Raw

structure Sample (Y : Alpha.Data) where
  x : ℝ
  B : ℝ
  β : ℝ
  l : ℝ
  t : ℝ
  r2 : ℝ
  fee : ℝ
  S : ℝ

namespace Sample
variable (P : Sample Y)
def node : Node := ⟨P.x,P.B,P.β,P.t⟩
def b := √P.B
def y := √(P.B-P.x*P.x)
def k := (1-P.x)/P.y
def o := P.y/P.b
def τ := (1-P.x/P.B)/P.o
def w := 1/√(1/P.B+1/Y.C)
def W := 1/√(1+P.k*P.k)
def L (s : ℝ) := √(P.k*P.k+s*s)
def cap (s : ℝ) := P.L s-Raw.alpha Y
def near := P.τ-P.t
def g₀ := P.o*(compressedSag P.w P.τ P.t+P.near*Raw.pair P.b P.l P.β+P.t*P.fee)
def d := P.S-P.x+P.g₀/Raw.a Y
def f₀ (s : ℝ) := (1-P.x)*compressedSag 1 (P.L s) (Raw.alpha Y)/P.L s
def f₂ (s : ℝ) :=
  Y.z*compressedSag P.W (1/Y.z) s+(1-Y.z*s)*Raw.pair 1 (P.L s) (Raw.alpha Y)+
  Y.z*s*compressedSag 1 (P.L s) (Raw.alpha Y)/P.L s
def turn (s : ℝ) := 1+P.W*P.W*(1/Y.z)*s
def free := P.S-P.d*P.x-P.B
def merit (s : ℝ) := P.free-P.f₀ s/Raw.a Y
def balance (s : ℝ) := Raw.R2 Y*(1/2)-Raw.q Y-P.f₂ s
def lifted (s : ℝ) := Raw.alpha Y+P.L s-Y.k
def compare (s : ℝ) :=
  let h := P.lifted s
  P.free-(1-P.x)*compressedSag 1 h (Raw.alpha Y)/(h*Raw.a Y)
def release := P.S*(1-P.x)+P.x*P.x-P.B-(1-P.x/P.B)*Raw.loss Y*P.x/Raw.a Y
def paid (s : ℝ) := P.release-P.f₀ s/Raw.a Y
def lower := √(Raw.alpha Y*Raw.alpha Y-P.k*P.k)
def extra := Raw.R2 Y*(1/2)-Raw.q Y-Y.z*compressedSag P.W (1/Y.z) P.lower
def discount :=
  let r := √(Raw.R2 Y)
  (P.W-r)*(5/3-(P.W*P.W+P.W*r+r*r)/(2*(P.W*P.W)))
def rest := Raw.R2 Y*(1/2)-Raw.q Y-Y.z*compressedSag P.W (1/Y.z) 0-
   (Raw.R2 Y-P.W*P.W)*(1/2)-Y.z*P.discount
end Sample

end PL01.Family.TwoQuery.Slate.Motion
