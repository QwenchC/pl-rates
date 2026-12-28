import Papers.SpireTariff
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Star
open Saddle Finset
variable {N k i j l n m : ℕ} {δ τ ξ ρ σ ε η β α μ κ a b c d r s t u v x y z : ℝ}

/-- The independent coordinates are the entries of M⁻¹1, the strict lower
triangle of M, the table and the multiplier. Unused entries are pinned. -/
abbrev Slot (N : ℕ) := Row N × Mat N × Mat N × ℝ
abbrev State (N : ℕ) := (ℝ × Slot N) × Row N
def initial (N : ℕ) : Slot N := (share N,0,base N,(2*weight N)^2)
def initialPt (N k : ℕ) : State N := ((0,initial N),origin N k)
def matrix (B : Slot N) := rebuild B.1 B.2.1
def table (B : Slot N) := B.2.2.1
def mult (B : Slot N) := B.2.2.2
def cost (k : ℕ) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) :=
  tariff k δ (Saddle.total B.1) A (table B)
def gain (k : ℕ) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) (p q : Ix N) :=
  mult B*(cost k δ B A (atom p q)-pair B.1 p q)
def load (k : ℕ) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) : Row N :=
  fun p => √(coeff N p^2-gain k δ B A p p)
def startT (k : ℕ) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) :=
  √(2*(1-δ^2*debitAt k (table B) (matrix B)))-δ*A.len
def factor (k : ℕ) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) :=
  startT k δ B A^2*Saddle.total (load k δ B A)
def update (k : ℕ) (δ : ℝ) (B : Slot N) (A : Jet (Ix N)) : Slot N :=
  let Y := load k δ B A
  let a := factor k δ B A
  ((fun p => Y p/a),
    (fun p q => if q<p then mult B*taxD k δ (Saddle.total B.1) A (table B) (matrix B) p q else 0),
    (fun p q => if q<p then 2*Y p*Y q+gain k δ B A p q else base N p q),a^2)

def arc (k : ℕ) (e : State N) (B : Slot N) :=
  finish (share N) (free N k) (matrix B) e.1.1 e.2
def pieceArc (k : ℕ) (w : Word (free N k)) (e : State N) (B : Slot N) :=
  Saddle.branch (share N) w (matrix B) e.1.1 e.2

def stepSlot (k : ℕ) (e : State N) : Slot N := update k e.1.1 e.1.2 (arc k e e.1.2)
def localNext (k : ℕ) (w : Word (free N k)) (e : State N) : Slot N :=
  update k e.1.1 e.1.2 (pieceArc k w e e.1.2)

def system (k : ℕ) (e : State N) : State N :=
  let B := stepSlot k e
  ((e.1.1,e.1.2-B+initial N),Saddle.bind (free N k) (arc k e B).gap e.2-
      gap k (table B) (matrix B)+origin N k)
def localSys (k : ℕ) (w : Word (free N k)) (e : State N) : State N :=
  let B := localNext k w e
  ((e.1.1,e.1.2-B+initial N),Saddle.bind (free N k) (pieceArc k w e B).gap e.2-
      gap k (table B) (matrix B)+origin N k)

@[simp] lemma matrix_initial (N : ℕ) : matrix (initial N)=seed N := rebuild_zero _
@[simp] lemma table_initial (N : ℕ) : table (initial N)=base N := rfl
@[simp] lemma mult_initial (N : ℕ) : mult (initial N)=(2*weight N)^2 := rfl

end PL01.Family.Coin.Fixed.Core.Star
