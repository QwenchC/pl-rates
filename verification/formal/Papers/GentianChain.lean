import Papers.GentianSegments
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Interp.Table.Example
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {k j : ℕ} {h b : ℝ} {d : Fin 3 → Site E} {Y : Fin 3 → ℕ → E}

namespace Path
abbrev Data := Fin 3 → Raw
def track (v : V) (ws : List V) : ℕ → V
  | 0 => v
  | j+1 => ws.getD j V.zero

@[simp] lemma initial (v : V) (ws : List V) : track v ws 0=v := rfl
@[simp] lemma step (v w : V) (ws : List V) (j : ℕ) :
    track v (w::ws) (j+1)=track w ws j := by cases j <;> rfl

def walls (r : V) (k : ℕ) (s : Raw) (S : Data) (j : ℕ) (v : V) :=
  every fun i => decide (0≤ slack r k s.e (S i) j v)

def edge (r : V) (k : ℕ) (s : Raw) (S : Data) (j : ℕ) (v w : V) :=
  decide ((k:ℤ)^4*r.prod (w.minus v) (w.minus v)≤(span j)^2*(2*s.e)) &&
    every fun i => decide
      (span j^2*s.e≤ slack r k s.e (S i) j v+slack r k s.e (S i) (j+1) w)

def check (r : V) (k : ℕ) (s : Raw) (S : Data) : ℕ → V → List V → Bool
  | j,v,[] => walls r k s S j v
  | j,v,w::ws => walls r k s S j v && edge r k s S j v w && check r k s S (j+1) w ws

variable {r v : V} {s : Raw} {S : Data} {ws : List V} {n : ℕ}
lemma all_walls (H : check r k s S j v ws=true) (hn : n≤ws.length) :
    walls r k s S (j+n) (track v ws n)=true := by
  induction ws generalizing j v n with
  | nil =>
    have : n=0 := by simpa using hn
    subst n;exact H
  | cons w ws ih =>
    simp only [check,Bool.and_eq_true] at H
    cases n with
    | zero => exact H.1.1
    | succ n =>
      rw [step,show j+(n+1)=j+1+n by omega]
      exact ih H.2 (by simpa using hn)

lemma all_edges (H : check r k s S j v ws=true) (hn : n<ws.length) :
    edge r k s S (j+n) (track v ws n) (track v ws (n+1))=true := by
  induction ws generalizing j v n with
  | nil => simp at hn
  | cons w ws ih =>
    simp only [check,Bool.and_eq_true] at H
    cases n with
    | zero => exact H.1.2
    | succ n =>
      rw [step,step v,show j+(n+1)=j+1+n by omega]
      exact ih H.2 (by simpa using hn)

end Path

end PL01.Family.Interp.Table.Example
