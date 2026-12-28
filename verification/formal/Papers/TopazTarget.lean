import Papers.TopazReturn
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin.Verify
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {d : Cell} {s : Source (N+1)} {r : Profile N}
  {i j : Ix N} {U V : Block (N+1)}
  {D H : Mat N} {x y : ℝ} {limit : ℕ}

namespace Part
variable (c : Part N) (s : Source (N+1))
def blank := {c.charge s with Q:=Accounts.zero N}
lemma blank_ok {c : Part N} {s : Source (N+1)} (h : c.Ready s limit r) :
    (c.blank s).Correct (strip (prices r.p r.δ r.price r.last)) :=
  ⟨h.weights.pivot,h.weights.α,h.weights.w,zero_ok N⟩
end Part

namespace Advice
variable (g : Advice N) (s : Source (N+1)) (c : Part N)
def target (z : Cell) : Block (N+1) := fun i j => if j < mid N then
    (if i=j then Cell.lift g.e*Cell.lift g.τ*g.diagB j else 0) +
    (if i=next N then Cell.lift g.e*Cell.lift g.τ*s.rows (mid N) j else 0) +
    (if i=mid N then (z*Cell.lift g.ρ-Cell.lift g.e)*Cell.lift g.τ*s.rows (mid N) j else 0)
  else 0
def carryB : Block (N+1) := fun i j =>
  if i < mid N ∧ j < mid N then (c.blank s).coef (g.proposal s true) i j-
    (c.blank s).coef s.rows i j-g.target s 1 i j else 0
def adjusted (z : Cell) : Block (N+1) := fun i j =>
  g.target s z i j+z*g.carryB s c i j+(c.blank s).coef s.rows i j
def fee :=
  (c.blank s).fee (g.proposal s true) (g.adjusted s c 1) +
  (c.blank s).fee (g.proposal s false) (g.adjusted s c (-1))
variable {s : Source (N+1)} {c : Part N}

lemma target_ok (h : c.Ready s limit r) (hd : d.Holds x) :
    enclose (g.target s d) (g.bonus.target r (g.mix s) x) := by
  intro i j
  rw [target,Bonus.target,←h.p,←h.q]
  split
  · apply Cell.Holds.add
    · apply Cell.Holds.add
      · split
        · exact ((Cell.exactValue _).mul (Cell.exactValue _)).mul (Cell.exactValue _)
        exact Cell.zero
      split
      · exact ((Cell.exactValue _).mul (Cell.exactValue _)).mul (s.increments _ _)
      exact Cell.zero
    split
    · exact (((hd.mul (Cell.exactValue _)).sub (Cell.exactValue _)).mul
        (Cell.exactValue _)).mul (s.increments _ _)
    exact Cell.zero
  exact Cell.zero

lemma carry_ok (h : c.Ready s limit r) :
    enclose (g.carryB s c) (carry r (g.mix s) g.bonus) := by
  intro i j
  rw [carryB,h.p,carry]
  split
  · exact (((Part.blank_ok h).coef (g.proposals h.p s).1 i j).sub
      ((Part.blank_ok h).coef s.increments i j)).sub (g.target_ok h Cell.one i j)
  exact Cell.zero

lemma adjusted_ok (h : c.Ready s limit r) (hd : d.Holds x) :
    enclose (g.adjusted s c d) (adjust (prices r.p r.δ r.price r.last)
      s.table (priceRow r (g.mix s) g.bonus x)) :=
  fun i j => ((g.target_ok h hd i j).add (hd.mul (g.carry_ok h i j))).add ((Part.blank_ok h).coef s.increments i j)

lemma fee_ok (h : c.Ready s limit r) :
    (g.fee s c).Holds (bonusFee r (g.mix s) g.bonus) := by
  have he := g.proposals h.p s
  exact ((Part.blank_ok h).fee he.1 (g.adjusted_ok h Cell.one)).add
    ((Part.blank_ok h).fee he.2 (g.adjusted_ok h Cell.one.neg))
end Advice

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin.Verify
