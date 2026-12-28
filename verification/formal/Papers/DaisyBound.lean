import Papers.DaisyBlocks
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Finset
variable {N i j k : ℕ} {δ x y a b e t : ℝ} {p q : Ix N} {D M W : Mat N}
  {A : Jet (Ix N)} {h : ℕ → ℝ}
variable {U V : Block (N+1)} {s : Source (N+1)} {d : Cell} {r : Run (N+1)}

structure Boxes (N : ℕ) where
  pivot : Ix N
  α : Cell
  w : Row (N+1)
  Q : Block (N+1)

namespace Boxes
variable (b : Boxes N)
def ζ (i : Ix N) := 1-tally (fun j => if i ≤ j then b.w j else 0)+
    (if i ≤ b.pivot then tally b.w-b.α else 0)
def raw (D : Block (N+1)) (i j : Ix N) :=
  b.ζ i*entryB D i j-stopB i j-b.w i*(yB D b.pivot j-yB D i j)-b.Q i j
def coef (D : Block (N+1)) (i j : Ix N) :=
  if j≤ i then b.raw D i j+(if j< i then b.raw D j i else 0) else 0
def fee (D W : Block (N+1)) :=
  tally fun i => tally fun j => absoluteB (b.coef D i j-W i j)*radiusB i.val*radiusB j.val

structure Correct (m : Mass N) : Prop where
  pivot : b.pivot=m.pivot
  α : b.α.Holds m.α
  w : fit b.w m.w
  Q : enclose b.Q m.Q

namespace Correct
variable {b : Boxes N} {m : Mass N} (c : b.Correct m)
include c
lemma ζ (i : Ix N) : (b.ζ i).Holds (m.ζ i) := by
  unfold Boxes.ζ Mass.ζ
  apply Cell.Holds.add
  · apply Cell.one.sub
    apply tally_ok
    intro j
    split
    · exact c.w j
    exact Cell.zero
  rw [c.pivot]
  split
  · exact (tally_ok c.w).sub c.α
  exact Cell.zero
lemma raw (h : enclose V D) : enclose (b.raw V) (m.raw D) :=
  fun i j => ((((c.ζ i).mul (entry_ok h i j)).sub (stop_ok i j)).sub
    ((c.w i).mul (by rw [c.pivot];exact (y_ok h _ _).sub (y_ok h _ _)))).sub (c.Q i j)

lemma coef (h : enclose V D) : enclose (b.coef V) (m.coef D) := by
  intro i j
  unfold Boxes.coef Mass.coef
  split
  · apply (c.raw h i j).add
    split
    · exact c.raw h _ _
    exact Cell.zero
  exact Cell.zero

lemma fee (h : enclose V D) (hw : enclose U W) :
    (b.fee V U).Holds (residual m D W) :=
  tally_ok fun i => tally_ok fun j =>
    ((absolute_ok ((c.coef h i j).sub (hw i j))).mul (radius_ok _)).mul (radius_ok _)
end Correct
end Boxes

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
