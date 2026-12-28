import Papers.TrellisDivision
import Papers.TrellisRoot
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
variable {x y z : ℝ} {i j k l n : ℕ}

abbrev Row (n : ℕ) := Fin n → Cell
abbrev Block (n : ℕ) := Fin n → Row n
def allFin (p : Fin n → Bool) := (List.finRange n).all p
def tally (f : Row n) := (List.finRange n).foldr (fun j s => f j+s) (0:Cell)
def applyRow (M : Block n) (q : Row n) (i : Fin n) := tally fun j => M i j*q j
def enclose (M : Block n) (G : Grid (Fin n)) := ∀ i j, (M i j).Holds (G i j)
def fit (u : Row n) (v : Vec (Fin n)) := ∀ i, (u i).Holds (v i)
lemma of_all {p : Fin n → Bool} (h : allFin p=true) (i : Fin n) : p i=true :=
  List.all_eq_true.mp h i (List.mem_finRange _)

lemma tally_ok {u : Row n} {v : Vec (Fin n)} (h : ∀ i, (u i).Holds (v i)) :
    (tally u).Holds (∑ i,v i) := by
  have aux (l : List (Fin n)) :
      (l.foldr (fun j s => u j+s) (0:Cell)).Holds (l.map v).sum := by
    induction l with
    | nil => exact Cell.zero
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons]
      exact (h i).add ih
  rw [←List.toFinset_finRange n,List.sum_toFinset _ (List.nodup_finRange _)]
  exact aux _

lemma apply_ok {M : Block n} {G : Grid (Fin n)} {u : Row n} {v : Vec (Fin n)}
    (h : enclose M G) (hu : fit u v) : fit (applyRow M u) (act G v) :=
  fun i => tally_ok fun j => (h i j).mul (hu j)

def small (a : Cell) (m : ℕ) := decide (a.mag ≤ m)

lemma small_val {m : ℕ} {a : Cell} (h : a.Holds x) (hs : small a m=true) :
    |x| ≤ value m :=
  h.abs.trans (Cell.ord (of_decide_eq_true hs))

lemma widened {m : ℕ} {a : Cell} (h : a.Holds x) (hp : |x-y| ≤ value m) :
    (a.widen m).Holds y := by
  have hl := h.1
  have hu := h.2
  change value (a.lo-m) ≤ y ∧ y ≤ value (a.hi+m)
  simp only [value,Int.cast_sub,Int.cast_add,sub_div,add_div] at *
  obtain ⟨h₁,h₂⟩ := abs_le.mp hp
  constructor <;> linarith only [h₁,h₂,hl,hu]

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
