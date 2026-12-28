import Papers.SailMatrix
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
variable {x y z : ℝ} {i j k l n : ℕ}

/-! Outward arithmetic for the finite tables in §2, with a fixed decimal grid. -/
def unit : ℕ := 10^152
lemma up : 0 < (unit:ℝ) := by norm_num [unit]
def value (a : ℤ) := (a:ℝ)/unit

structure Cell where
  lo : ℤ
  hi : ℤ
  deriving Inhabited

namespace Cell
def lift (a : ℤ) : Cell := ⟨a,a⟩
def nat (a : ℕ) : Cell := lift (a*unit : ℕ)
instance : OfNat Cell n := ⟨nat n⟩
def add (a b : Cell) : Cell := ⟨a.lo+b.lo,a.hi+b.hi⟩
def sub (a b : Cell) : Cell := ⟨a.lo-b.hi,a.hi-b.lo⟩
def neg (a : Cell) : Cell := ⟨-a.hi,-a.lo⟩
def mul (a b : Cell) : Cell :=
  let l := a.lo*b.lo
  let m := a.lo*b.hi
  let n := a.hi*b.lo
  let u := a.hi*b.hi
  ⟨min (min l m) (min n u)/unit,-(-(max (max l m) (max n u))/unit)⟩
def inv (a : Cell) : Cell := ⟨(unit:ℤ)^2/a.hi,-(-((unit:ℤ)^2)/a.lo)⟩
def root (a : Cell) : Cell :=
  ⟨Nat.sqrt (a.lo.toNat*unit),Nat.sqrt (a.hi.toNat*unit)+1⟩
def mag (a : Cell) : ℤ := max (-a.lo) a.hi
def trim (a : Cell) : Cell := lift a.mag
def widen (a : Cell) (n : ℕ) : Cell := ⟨a.lo-n,a.hi+n⟩
def pos (a : Cell) := decide (0 < a.lo)
def nn (a : Cell) := decide (0 ≤ a.lo)
def lt (a b : Cell) := decide (a.hi < b.lo)
def le (a b : Cell) := decide (a.hi ≤ b.lo)
def inside (a b : Cell) := decide (b.lo ≤ a.lo) && decide (a.hi ≤ b.hi)
def Holds (a : Cell) (x : ℝ) := value a.lo ≤ x ∧ x ≤ value a.hi

instance : Add Cell := ⟨add⟩
instance : Sub Cell := ⟨sub⟩
instance : Mul Cell := ⟨mul⟩
instance : Neg Cell := ⟨neg⟩
instance : Div Cell := ⟨fun a b => a*inv b⟩
def sq (a : Cell) := a*a
end Cell

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
