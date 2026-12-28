import Papers.TrellisCourse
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

def digit (ds : List (List ℕ)) (i j : ℕ) := (ds[i]?.getD [])[j]?.getD 0

structure Source (n : ℕ) where
  m : List (List ℕ)
  coeff : List (List ℕ)
  denom : ℕ
  price : ℕ

namespace Source
variable (s : Source n)
def rawGram (i j : Fin n) := digit s.m (max i.val j.val) (min i.val j.val)
def delta := √((s.denom:ℝ)⁻¹)
def step := (Cell.nat s.denom).inv.root
def p := 1/((s.denom:ℝ)+1)
def matrix (i j : Fin n) := value (s.rawGram i j)
def block (i j : Fin n) := Cell.lift (s.rawGram i j)
def factor : Cell := Cell.lift (unit+10^108:ℕ)
def large : Block n := fun i j => s.block i j*factor
def bigger (i j : Fin n) := s.matrix i j*value (unit+10^108:ℕ)
def entry (i j : Fin n) := digit s.coeff i.val j.val
def table (i j : Fin n) := value (s.entry i j)
def rows (i j : Fin n) := Cell.lift (s.entry i j)
def ok := (Cell.nat s.denom).pos && major s.block && major s.large

lemma original : enclose s.block s.matrix := fun _ _ => Cell.exactValue _
lemma expanded : enclose s.large s.bigger := fun i j =>
  (s.original i j).mul (Cell.exactValue _)
lemma increments : enclose s.rows s.table := fun _ _ => Cell.exactValue _
lemma symmetric : symm s.matrix := by
  intro i j
  unfold matrix rawGram
  rw [max_comm i.val,min_comm i.val]

structure Verified (s : Source n) : Prop where
  hd : 0 < s.delta
  hδ : s.step.Holds s.delta
  p : s.p=s.delta^2/(1+s.delta^2)
  base : Major s.matrix
  big : Major s.bigger

variable {s}
lemma verify (h : s.ok=true) : s.Verified := by
  simp only [ok,Bool.and_eq_true] at h
  have hp := (Cell.natValue s.denom).pos h.1.1
  refine ⟨by unfold delta; positivity,((Cell.natValue s.denom).inv h.1.1).root,?_,
    major_ok s.original s.symmetric h.1.2,major_ok s.expanded ?_ h.2⟩
  · unfold p delta
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  intro i j
  rw [bigger,bigger,s.symmetric i j]
end Source

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
