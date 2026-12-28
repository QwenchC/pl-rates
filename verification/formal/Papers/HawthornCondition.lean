import Papers.HawthornRecurrence
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
open PL01.Family.Coin.Fixed.Core.Star Star.Play Finset
variable {N i j k l : ℕ} {δ x y : ℝ} {p q : Ix N} {D M : Mat N}
  {U : Block (N+1)} {s : Source (N+1)}

def height (δ : ℝ) (D M : Mat N) (i : ℕ) := 1-δ^2*debitAt i D M
def prize (δ : ℝ) (D M : Mat N) :=
  height δ D M N+δ^2*M (Fin.last N) (Fin.last N)/2
def heightB (s : Source (N+1)) (i : ℕ) := 1-s.step.sq*debitB s.rows s.large i
def prizeB (s : Source (N+1)) :=
  heightB s N+s.step.sq*s.large (Fin.last N) (Fin.last N)/2

def sufficesAt (s : Source (N+1)) (i : ℕ) (r : Run (N+1)) (j : Ix N) :=
  let a := r.finish s.step
  if j.val=i ∨ j.val=i+1 then a.g.active j
  else (a.state.t.sq/2-s.step*applyRow s.large a.state.path j-r.init.speed.sq/2).le
    (s.step.sq*gapB s.rows s.large i j.val)

def accepted (s : Source (N+1)) (i : ℕ) (r : Run (N+1)) :=
  r.passed s.large s.step && (heightB s i).nn &&
    (2*heightB s i).le (r.finish s.step).state.t.sq && allFin (sufficesAt s i r)

structure Available (s : Source (N+1)) : Prop where
  verified : s.Verified
  pos : 0 < N
  rows : ∀ i < N, ∃ r, accepted s i r=true

lemma height_ok (h : s.Verified) (i : ℕ) :
    (heightB s i).Holds (height s.delta s.table s.bigger i) :=
  Cell.one.sub (h.hδ.sq.mul (s.increments.debit s.expanded i))

lemma prize_ok (h : s.Verified) : (prizeB s).Holds (prize s.delta s.table s.bigger) :=
  (height_ok h N).add ((h.hδ.sq.mul (s.expanded _ _)).div Cell.two rfl)

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
