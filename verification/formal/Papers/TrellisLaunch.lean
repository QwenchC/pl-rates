import Papers.TrellisSolve
import Papers.TrellisScale
import Papers.WakeRow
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

structure Track (n : ℕ) where
  t : Cell
  v : Row n
  L : Cell
  path : Row n
  first : Row n
  second : Block n

structure Tied (U : Track n) (A : Jet (Fin n)) : Prop where
  time : U.t.Holds A.t
  v : fit U.v A.v
  L : U.L.Holds A.L
  path : fit U.path A.path
  first : fit U.first A.first
  second : enclose U.second A.second

namespace Guess
variable (g : Guess n)
def speed := 1/g.weight.root
def start : Track n :=
  ⟨g.speed,fun i => g.speed*g.bound i,1/g.speed,fun _ => 0,fun _ => 0,fun _ _ => 0⟩
def launchGood (M : Block n) :=
  g.full && g.good M && g.weight.pos && g.weight.root.pos && g.speed.pos

structure Launched (g : Guess n) (G : Grid (Fin n)) : Prop where
  positive : ∀ i, 0 < coef G Finset.univ i
  mass : 0 < Saddle.mass G
  start : Tied g.start (launch G)
  speed : g.speed.Holds (Saddle.speed G)

variable {g}
lemma initial (h : g.launchGood M=true) (hm : Major G) (hM : enclose M G) :
    Launched g G := by
  simp only [launchGood,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha,hg⟩,hp⟩,hr⟩,hs⟩ := h
  have hu := g.univ ha
  have hw := mass hm hM hg
  have hv := bounds hm hM hg
  have hi := positive hm hM hg
  rw [hu] at hw hv hi
  have hx := Cell.one.div hw.root hr
  refine ⟨fun i => hi i (mem_univ _),hw.pos hp,?_,hx⟩
  exact ⟨hx,fun i => hx.mul (hv i),Cell.one.div hx hs,
    fun _ => Cell.zero,fun _ => Cell.zero,fun _ _ => Cell.zero⟩
end Guess

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
