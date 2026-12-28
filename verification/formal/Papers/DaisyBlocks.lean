import Papers.LaurelResidual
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

def absoluteB (d : Cell) : Cell := ⟨0,d.mag⟩
lemma absolute_ok (h : d.Holds x) : (absoluteB d).Holds |x| :=
  ⟨by change value 0 ≤ |x|; simp [value],h.abs⟩
def radiusB (i : ℕ) := Cell.nat (2*5^i)
lemma radius_ok (i : ℕ) : (radiusB i).Holds (radius i) := by
  have e : radius i = ((2*5^i : ℕ) : ℝ) := by simp [radius]
  rw [e];exact Cell.natValue _

def modest (V : Block (N+1)) := allFin (fun i => allFin fun j =>
  if j< i then (absoluteB (V i j)).le (Cell.nat 3) else true)
lemma modest_ok (h : enclose V D) (hv : modest V=true) : Modest D := by
  intro i j hj
  have hh := of_all (of_all hv i) j
  rw [ite_eq_left hj] at hh
  simpa using (absolute_ok (h i j)).le (Cell.natValue _) hh

def sumB (i : Ix N) (f : Row (N+1)) := tally fun j => if j ≤ i then f j else 0
lemma sumB_ok {f : Row (N+1)} {g : Star.Row N} (h : fit f g) (i : Ix N) :
    (sumB i f).Holds (subtotal i g) := by
  apply tally_ok
  intro j
  split
  · exact h j
  exact Cell.zero

def yB (V : Block (N+1)) (i j : Ix N) :=
  (if j ≤ i then (1:Cell) else 0)+sumB i (fun l => if j<l then V l j else 0)
def entryB (V : Block (N+1)) (i j : Ix N) :=
  (if j=i then (if i.val=0 then (1:Cell)/2 else 1) else 0)+if j< i then V i j else 0
def stopB (i j : Ix N) := if i=Fin.last N then (if j=i then (1:Cell)/2 else 0) else 0

lemma y_ok (h : enclose V D) : enclose (yB V) (Y D) := by
  intro i j
  unfold yB Y
  apply Cell.Holds.add
  · split <;> first | exact Cell.one | exact Cell.zero
  apply sumB_ok
  intro l
  dsimp only
  split
  · exact h _ _
  exact Cell.zero
lemma entry_ok (h : enclose V D) : enclose (entryB V) (entry D) := by
  intro i j
  unfold entryB entry
  apply Cell.Holds.add
  · split_ifs <;> first | exact Cell.one.div Cell.two rfl | exact Cell.one | exact Cell.zero
  split
  · exact h _ _
  exact Cell.zero
lemma stop_ok (i j : Ix N) : (stopB i j).Holds (stop i j) := by
  unfold stopB stop
  split_ifs <;> first | exact Cell.one.div Cell.two rfl | exact Cell.zero

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts
