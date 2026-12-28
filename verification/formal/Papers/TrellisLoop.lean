import Papers.TrellisLaunch
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
variable {x y z : ℝ} {i j k l n : ℕ}
open Finset
variable {G : Grid (Fin n)} {M : Block n} {I J : Finset (Fin n)} {v w : Vec (Fin n)}
variable {δ : ℝ} {d : Cell} {A : Jet (Fin n)}
variable {U : Track n}

structure Loop (n : ℕ) where
  guess : Guess n
  angle : Turn.Angle

namespace Loop
variable (b : Loop n)
def mask := b.guess.mask
def den (U : Track n) := 1-b.guess.weight*U.t.sq
def F (U : Track n) := (b.guess.weight/b.den U).root
def D (U : Track n) : Row n :=
  fun i => (b.guess.bound i-b.guess.weight*U.t*U.v i)/b.den U
def B (U : Track n) := -(b.F U).sq*U.t
def stretch (d : Cell) (U : Track n) := b.angle.rotB d (b.F U) 1 (b.B U)
def check (M : Block n) (d : Cell) (U : Track n) :=
  b.guess.good M && b.guess.weight.pos && (b.den U).pos &&
    b.angle.checkedFor d (b.F U) && (b.stretch d U).pos &&
      allFin (fun i => b.guess.active i || (1-applyRow M (b.D U) i).pos)
def next (d : Cell) (U : Track n) : Track n where
  t := b.angle.rotB d (b.F U) U.t 1
  v i := b.angle.rotB d (b.F U) (U.v i) (b.D U i)
  L := U.L/b.stretch d U
  path i := U.path i+b.angle.momB d (b.F U) (U.v i) (d*b.D U i) 1 (b.B U)
  first i := U.first i+U.L*b.angle.meanB d (b.F U) (U.v i) (b.D U i)
  second i j := U.second i j+
    U.L*b.angle.momB d (b.F U) (U.v i) (d*b.D U i) (U.v j) (b.D U j)
def h (G : Grid (Fin n)) (δ : ℝ) (A : Jet (Fin n)) :=
  b.angle.arc δ (freq G b.mask A.t)
def toJet (G : Grid (Fin n)) (δ : ℝ) (A : Jet (Fin n)) :=
  fly G δ b.mask A (b.h G δ A)

structure Ready (b : Loop n) (G : Grid (Fin n)) (δ : ℝ) (d : Cell)
    (U : Track n) (A : Jet (Fin n)) : Prop where
  angle : b.angle.Fit d (b.F U) δ (freq G b.mask A.t)
  D : fit (b.D U) (aimed G b.mask A)
  B : (b.B U).Holds (bend G b.mask A.t)
  stretch : (b.stretch d U).Holds (dilation G δ b.mask A.t (b.h G δ A))
  pos : (b.stretch d U).pos=true
  leg : Leg G δ b.mask A (b.h G δ A)
end Loop

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
