import Papers.TrellisAdvance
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

structure Course (n : ℕ) where
  g : Guess n
  state : Track n

namespace Course
variable (a : Course n)
def advance (d : Cell) (b : Loop n) : Course n := ⟨b.guess,b.next d a.state⟩
def follow (d : Cell) (bs : List (Loop n)) := bs.foldl (fun (u : Course n) b => u.advance d b) a
def passes (M : Block n) (d : Cell) : Course n → List (Loop n) → Bool
  | _,[] => true
  | a,b::bs => b.guess.shrinks a.g && b.check M d a.state && passes M d (a.advance d b) bs
def Realized (G : Grid (Fin n)) (δ : ℝ) :=
  ∃ A, Route G δ a.g.mask A ∧ Tied a.state A
variable {a}
lemma realization (hm : Major G) (hM : enclose M G) (hd : 0 < δ)
    (hδ : d.Holds δ) {bs : List (Loop n)} (ha : a.Realized G δ)
    (hv : passes M d a bs=true) : (a.follow d bs).Realized G δ := by
  induction bs generalizing a with
  | nil => exact ha
  | cons b bs ih =>
    rw [passes,Bool.and_eq_true,Bool.and_eq_true] at hv
    obtain ⟨A,hR,hA⟩ := ha
    have h := Loop.valid hv.1.2 hm hM hd hδ (hR.tp hd).le hA
    have hp := (b.angle.range h.angle.good hd h.leg.axis.fp).1
    have ht := Route.step hR (Guess.subset _ _ hv.1.1) hp.le h.leg
    exact ih (a:=a.advance d b) ⟨_,ht,h.step hA⟩ hv.2
end Course

structure Run (n : ℕ) where
  init : Guess n
  steps : List (Loop n)

namespace Run
variable (r : Run n)
def start : Course n := ⟨r.init,r.init.start⟩
def finish (d : Cell) := r.start.follow d r.steps
def passed (M : Block n) (d : Cell) :=
  r.init.launchGood M && Course.passes M d r.start r.steps

variable {r}
lemma valid (hm : Major G) (hM : enclose M G) (hd : 0 < δ) (hδ : d.Holds δ)
    (hp : r.passed M d=true) :
    r.init.Launched G ∧ (r.finish d).Realized G δ := by
  obtain ⟨hi,he⟩ := Bool.and_eq_true_iff.mp hp
  have hs := Guess.initial hi hm hM
  refine ⟨hs,Course.realization hm hM hd hδ ?_ he⟩
  change ∃ A, Route G δ r.init.mask A ∧ Tied r.init.start A
  rw [r.init.univ (show r.init.full=true from by
    simp only [Guess.launchGood,Bool.and_eq_true] at hi
    exact hi.1.1.1.1)]
  exact ⟨_,.start (hm.regular _) hs.mass,hs.start⟩
end Run

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
