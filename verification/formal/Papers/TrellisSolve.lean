import Papers.TrellisMajor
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

def slackQ : ℕ := 10^24
structure Guess (n : ℕ) where
  coeff : List ℕ

namespace Guess
variable (d e : Guess n)
def raw (i : Fin n) := d.coeff[i.val]?.getD 0
def active (i : Fin n) := decide (0 < d.raw i)
def mask := univ.filter fun i => d.active i=true
def candidate (i : Fin n) := value (d.raw i)
def cents (i : Fin n) := Cell.lift (d.raw i)
def bound (i : Fin n) := (d.cents i).widen slackQ
def good (M : Block n) :=
  allFin fun i => !d.active i ||
    (small (applyRow M d.cents i-1) slackQ && (d.bound i).pos)
def weight := tally d.bound
def full := allFin d.active
def shrinks := allFin fun i => !d.active i || e.active i

lemma valid : fit d.cents d.candidate := fun _ => Cell.exactValue _
lemma mem {i : Fin n} : i∈d.mask ↔ d.active i=true := by simp [mask]
lemma subset (h : d.shrinks e=true) : d.mask ⊆ e.mask := by
  intro i hi
  have hp := of_all h i
  rw [mem] at hi ⊢
  simpa [hi] using hp
lemma univ (h : d.full=true) : d.mask=Finset.univ :=
  eq_univ_of_forall fun i => (d.mem).mpr (of_all h i)

variable {d}
lemma bounds (hm : Major G) (hM : enclose M G) (h : d.good M=true) :
    fit d.bound (coef G d.mask) := by
  have hr := hm.regular d.mask
  have hb (i : Fin n) :
      |(part G d.mask).mulVec (d.candidate-coef G d.mask) i| ≤ value slackQ := by
    rw [Matrix.mulVec_sub,hr.solve,Pi.sub_apply,part_apply,rhs]
    by_cases hu : i ∈ d.mask
    · rw [ite_eq_left hu,ite_eq_left hu]
      have hh := of_all h i
      have hi := (d.mem).mp hu
      simp only [hi,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hh
      exact small_val ((apply_ok hM d.valid i).sub Cell.one) hh.1
    rw [ite_eq_right hu,ite_eq_right hu]
    have hi : d.raw i=0 := by
      by_contra he
      exact hu ((d.mem).mpr (decide_eq_true (Nat.pos_of_ne_zero he)))
    rw [candidate,hi]
    simp [value]
    positivity
  exact fun i => widened (d.valid i) (hm.cap _ hb i)

lemma positive (hm : Major G) (hM : enclose M G) (h : d.good M=true)
    (i : Fin n) (hi : i ∈ d.mask) : 0 < coef G d.mask i := by
  have hh := of_all h i
  simp only [d.mem.mp hi,Bool.not_true,Bool.false_or,Bool.and_eq_true] at hh
  exact (bounds hm hM h i).pos hh.2

lemma mass (hm : Major G) (hM : enclose M G) (h : d.good M=true) :
    d.weight.Holds (weightI G d.mask) := tally_ok (bounds hm hM h)
end Guess

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
