import Papers.DaisyBound
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Finset
variable {N i j k : ℕ} {δ x y a b e t : ℝ} {p q : Ix N} {D M W : Mat N}
  {A : Jet (Ix N)}
variable {U V : Block (N+1)} {s : Source (N+1)} {d : Cell} {r : Run (N+1)}

def mult (s : Source (N+1)) := value s.price/√2
def multB (s : Source (N+1)) := Cell.lift s.price/(2:Cell).root
def rateB (x : Cell) (U : Track (N+1)) := x/tally U.first
def earnB (x : Cell) (U : Track (N+1)) := x/U.t
def pricesB (p : Ix N) (d x : Cell) (U : Track (N+1)) : Boxes N where
  pivot := p
  α := earnB x U*d.sq
  w i := rateB x U*d*(U.L*U.v i)
  Q i j := rateB x U/2*U.second i j
def endpointB (d x : Cell) (U : Track (N+1)) := 1-d.sq*earnB x U
def zero (N : ℕ) : Block (N+1) := fun _ _ => 0

lemma mult_ok (s : Source (N+1)) : (multB s).Holds (mult s) :=
  (Cell.exactValue _).div Cell.two.root (by decide +kernel)
lemma zero_ok (N : ℕ) : enclose (zero N) 0 := fun _ _ => Cell.zero

variable {U₀ : Track (N+1)} {u : Cell}
structure Data (p : Ix N) (d u : Cell) (U : Track (N+1)) (δ x : ℝ) (A : Jet (Ix N)) : Prop where
  dx : d.Holds δ
  mx : u.Holds x
  tied : Tied U A
  tp : U.t.pos=true
  fp : (tally U.first).pos=true
  positive : 0 < δ

namespace Data
variable (h : Data p d u U₀ δ x A)
include h
lemma rate : (rateB u U₀).Holds (chargeRate x A) :=
  h.mx.div (tally_ok h.tied.first) h.fp
lemma earn : (earnB u U₀).Holds (Accounts.earn x A) := h.mx.div h.tied.time h.tp
lemma bounds : (pricesB p d u U₀).Correct (prices p δ x A) :=
  ⟨rfl,h.earn.mul h.dx.sq,fun i => (h.rate.mul h.dx).mul (h.tied.L.mul (h.tied.v i)),
    fun i j => (h.rate.div Cell.two rfl).mul (h.tied.second i j)⟩
lemma end_ok : (endpointB d u U₀).Holds (endpoint δ x A) :=
  Cell.one.sub (h.dx.sq.mul h.earn)
end Data

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
