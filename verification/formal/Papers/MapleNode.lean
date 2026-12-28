import Papers.KelpShort
import Papers.KelpPeak
import Papers.JuniperExact
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}

/-- Coordinates on a varying second path, keeping the first radius, the final
height and the objective fixed. Directions are signed at the level of the
formula so differentiation does not require choosing a side at a switch. -/
structure Node where
  x : ℝ
  B : ℝ
  β : ℝ
  t : ℝ

def origin (X : Chart) : Node := ⟨X.x,X.B,X.β,X.t⟩

namespace Node
variable (P : Node)
def b := √P.B
def y := √(P.B-P.x^2)
def k := (1-P.x)/P.y
def o := P.y/P.b
def τ := (1-P.x/P.B)/P.o
def w (z : ℝ) := 1/√(1/P.B+1/z^2)
def l (z : ℝ) := lengthT z P.t
def r2 := 1/(1/P.B+P.β^2)
def r := Pattern.reach P.b P.β
def J₂ (z : ℝ) := j₂ P.b (P.l z) P.β
def J₀ (z : ℝ) := j₀ P.o (P.w z) P.τ P.t P.b (P.l z) P.β
def trimmed (z : ℝ) := clipped z P.b P.o (P.w z) P.τ P.t P.β
def S (X : Chart) := (X.R2-P.r2)/(2*X.a)
def d (X : Chart) := P.S X-P.x+P.J₀ X.z/X.a
def paid (X : Chart) := P.S X-P.x+P.trimmed X.z/X.a
def free (X : Chart) := P.S X-P.d X*P.x-P.B
def net (X : Chart) := X.a*P.free X
def margin (X : Chart) (s : ℝ) :=
  P.free X-pointFee P.x X.α P.k s/X.a
def balance (X : Chart) (s : ℝ) := X.R2/2-X.q-westFee X.z X.α P.k s
def before (X : Chart) := P.r2/2-P.J₂ X.z=X.q
structure Good (z : ℝ) : Prop where
  pos : 0<P.B
  side : P.x^2<P.B
  front : P.x<1
  zpos : 0<z
  tail : 0<P.β
end Node

structure Along (X : Chart) (v : ℝ → Node) : Prop where
  root : v 0=origin X
  x : DifferentiableAt ℝ (fun t => (v t).x) 0
  B : DifferentiableAt ℝ (fun t => (v t).B) 0
  β : DifferentiableAt ℝ (fun t => (v t).β) 0
  t : DifferentiableAt ℝ (fun t => (v t).t) 0
  before : ∀ᶠ t in 𝓝 0,(v t).before X

end PL01.Family.TwoQuery.Slate.Motion
