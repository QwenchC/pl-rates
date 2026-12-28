import Papers.TopazStart
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin.Verify
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open PL01.Family.Coin.Fixed.Core.Star
variable {N : ℕ} {d : Cell} {s : Source (N+1)} {r : Profile N}
  {m : Mix N} {b : Bonus N} {i j : Ix N} {U V : Block (N+1)}
  {D H : Mat N} {x y : ℝ} {limit : ℕ}

structure Advice (N : ℕ) where
  up : List (List ℕ)
  down : List (List ℕ)
  c : ℕ
  τ : ℕ
  D : List ℕ
  e : ℕ
  ρ : ℕ
  a : List ℕ

def encoded (U : List (List ℕ)) (i j : Ix N) := value (digit U i.val j.val)
def encodedB (U : List (List ℕ)) (i j : Ix N) := Cell.lift (digit U i.val j.val)
lemma encoded_ok (a : List (List ℕ)) : enclose (encodedB (N:=N) a) (encoded a) :=
  fun _ _ => Cell.exactValue _

namespace Advice
variable (g : Advice N)
def propagation (i : Ix N) := g.D[i.val]?.getD 0
def diagonal (i : Ix N) := g.a[i.val]?.getD 0
def mix (s : Source (N+1)) : Mix N :=
  ⟨s.table,encoded g.up,value g.c,value g.τ,fun i => value (g.propagation i)⟩
def bonus : Bonus N :=
  ⟨value g.e,value g.ρ,fun i => value (g.diagonal i)⟩
def rounded (positive : Bool) : Mat N := encoded (if positive then g.up else g.down)
def proposal (s : Source (N+1)) (positive : Bool) : Block (N+1) := fun i j =>
  if i=mid N then (Cell.lift g.c+(if positive then Cell.lift g.τ else -Cell.lift g.τ))*s.rows i j
  else encodedB g.up i j
def propB (i : Ix N) := Cell.lift (g.propagation i)
def diagB (i : Ix N) := Cell.lift (g.diagonal i)
def row (j : Ix N) := tally fun i => if i < j then
    absoluteB (encodedB g.up j i)*g.propB i else 0
def domain :=
  (Cell.lift g.τ).pos && (Cell.lift g.τ).le (Cell.lift g.c) &&
    (1:Cell).le (g.propB (mid N)) &&
    allFin fun j => allFin fun i => if mid N < j ∧ j.val=i.val+1 then
      (g.propB i+g.row j).le (g.propB j) else true

lemma valid (h : g.domain=true) (hp : mid N=r.p) (s : Source (N+1)) :
    (g.mix s).Valid r := by
  simp only [domain,Bool.and_eq_true] at h
  refine ⟨(Cell.exactValue _).pos h.1.1.1,(Cell.exactValue _).le (Cell.exactValue _) h.1.1.2,
    fun i => by change 0 ≤ value (g.propagation i);unfold value;positivity,
    ?_,?_⟩
  · rw [←hp]
    exact Cell.one.le (Cell.exactValue _) h.1.2
  intro i j hj hi
  rw [←hp] at hj
  have he := of_all (of_all h.2 j) i
  rw [ite_eq_left (And.intro hj hi)] at he
  have hu : (g.row j).Holds ((g.mix s).rowCost j) := by
    apply tally_ok
    intro k
    split
    · exact (absolute_ok (encoded_ok (N:=N) _ _ _)).mul (Cell.exactValue _)
    exact Cell.zero
  exact ((Cell.exactValue _).add hu).le (Cell.exactValue _) he

lemma proposals (hp : mid N=r.p) (s : Source (N+1)) :
    enclose (g.proposal s true) ((g.mix s).plus r) ∧
    enclose (g.proposal s false) ((g.mix s).minus r) := by
  constructor
  · intro i j
    simp only [proposal,hp,ite_true,Mix.plus,Mix.branch,mix]
    split
    · exact ((Cell.exactValue _).add (Cell.exactValue _)).mul (s.increments i j)
    exact encoded_ok (N:=N) _ _ _
  intro i j
  simp only [proposal,hp,Bool.false_eq_true,ite_false,Mix.minus,Mix.branch,mix]
  split
  · exact ((Cell.exactValue _).add (Cell.exactValue _).neg).mul (s.increments i j)
  exact encoded_ok (N:=N) _ _ _
end Advice

end PL01.Family.Coin.Fixed.Core.Saddle.Directed.Accounts.Twin.Verify
