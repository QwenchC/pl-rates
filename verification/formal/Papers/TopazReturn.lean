import Papers.TopazConstants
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

namespace Advice
variable (g : Advice N) (s : Source (N+1)) (c : Part N)

def radius := tally (fun j => if j < mid N then (s.rows (mid N) j).sq/g.diagB j else 0)
def goodD := allFin fun i => if i < mid N then (g.diagB i).pos else true
def factor := Cell.lift g.e*Cell.lift g.τ-
  (Cell.lift g.ρ+Cell.lift g.e*c.B s g/2)*(Cell.lift g.τ).sq*g.radius s
def gain := g.factor s c*g.diagB 0*2/(1+s.step.sq)
def guard := g.goodD && (Cell.lift g.e).pos && (Cell.lift g.e*c.A s).le 1 &&
  (g.factor s c).nn && (1+s.step.sq).pos

variable {s : Source (N+1)} {c : Part N}

lemma active (hg : g.goodD=true) (hi : i < mid N) : (g.diagB i).pos=true := by
  simpa only [ite_eq_left hi] using of_all hg i

lemma radius_ok (hp : mid N=r.p) (hg : g.goodD=true) (s : Source (N+1)) :
    (g.radius s).Holds (g.bonus.rV r (g.mix s)) := by
  rw [Bonus.rV,←hp,firstSum]
  apply tally_ok
  intro j
  split
  next hj => exact (s.increments _ _).sq.div (Cell.exactValue _) (g.active hg hj)
  exact Cell.zero

lemma factor_ok (h : c.Ready s limit r) (hd : c.denominators s=true) (hg : g.goodD=true) :
    (g.factor s c).Holds (g.bonus.coeff r (g.mix s)) :=
  ((Cell.exactValue _).mul (Cell.exactValue _)).sub
    ((((Cell.exactValue _).add (((Cell.exactValue _).mul (h.B_ok hd g)).div Cell.two rfl)).mul
      (Cell.exactValue _).sq).mul (g.radius_ok h.p hg s))

lemma guard_ok (h : c.Ready s limit r) (hd : c.denominators s=true) (hg : g.guard s c=true) :
    g.bonus.Good r (g.mix s) ∧ (g.gain s c).Holds (g.bonus.gain r (g.mix s)) := by
  simp only [guard,Bool.and_eq_true] at hg
  obtain ⟨⟨⟨⟨hv,he⟩,ha⟩,ht⟩,hp⟩ := hg
  have hk := g.factor_ok h hd hv
  refine ⟨⟨(Cell.exactValue _).pos he,?_,?_,((Cell.exactValue _).mul
    (h.A_ok hd)).le Cell.one ha,hk.nn ht⟩,
    ((hk.mul (Cell.exactValue _)).mul Cell.two).div (Cell.one.add h.δ.sq) hp⟩
  · change 0 ≤ value g.ρ
    unfold value
    positivity
  intro i hi
  rw [←h.p] at hi
  exact (Cell.exactValue _).pos (g.active hv hi)
end Advice

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin.Verify
