import Papers.BerylTests
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}
namespace Probe
variable {α β' : Type} [Fintype α] [Fintype β'] [DecidableEq α] [DecidableEq β']

abbrev Slot (α β' : Type) := Fin 5 ⊕ ((α ⊕ β') × Fin 4)
abbrev Box (α β' : Type) := Option (α ⊕ β')
abbrev Key (α β' : Type) := Slot α β' ⊕ Box α β'
variable (J : Chart α β')

noncomputable def supply (v : Slot α β' → ℝ) : Book α β' where
  L i := max 0 (v (.inr (i,0)))
  P i := if i=J.B then 0 else v (.inr (i,1))
  R i := if i=J.B then 0 else max 0 (v (.inr (i,2)))
  time i := if i=J.far then 0 else v (.inr (.inl i,3))
  α := max 0 (v (.inl 0))
  U := v (.inl 1)
  x := v (.inl 2)
  depth := v (.inl 3)
  pad := v (.inl 4)

noncomputable def entry (v : Key α β' → ℝ) :=
  supply J (fun i => v (.inl i))

@[macro_inline] def data : Data (entry J) where
  l i := Pipe.zero.top (Pipe.var (ι:=Key α β') (.inl (.inr (i,0))))
  p i := by
    by_cases h : i=J.B
    · exact Pipe.zero.cast (by intro;simp [entry,supply,h])
    exact (Pipe.var (ι:=Key α β') (.inl (.inr (i,1)))).cast (by intro;simp [entry,supply,h])
  r i := by
    by_cases h : i=J.B
    · exact Pipe.zero.cast (by intro;simp [entry,supply,h])
    exact (Pipe.zero.top (Pipe.var (ι:=Key α β') (.inl (.inr (i,2))))).cast (by intro;simp [entry,supply,h])
  time i := by
    by_cases h : i=J.far
    · exact Pipe.zero.cast (by intro;simp [entry,supply,h])
    exact (Pipe.var (ι:=Key α β') (.inl (.inr (.inl i,3)))).cast (by intro;simp [entry,supply,h])
  cost := Pipe.zero.top (Pipe.var (ι:=Key α β') (.inl (.inl 0)))
  first := Pipe.var (ι:=Key α β') (.inl (.inl 1))
  second := Pipe.var (ι:=Key α β') (.inl (.inl 2))
  depth := Pipe.var (ι:=Key α β') (.inl (.inl 3))
  pad := Pipe.var (ι:=Key α β') (.inl (.inl 4))

def put (v : Key α β' → ℝ) : ℝ := v (.inr none)
def one (v : Key α β' → ℝ) (i : α ⊕ β') := v (.inr (some i))
def two (v : Key α β' → ℝ) (i : α) := v (.inr (some (.inl i)))

def clean (c y : ℚ) (v : Key α β' → ℝ) :=
  let M := entry J v
  0<(c:ℝ) ∧ 0<M.depth ∧ 0<M.pad ∧ M.U^2+M.x^2<(c:ℝ)^2 ∧ (y:ℝ)<M.reward c J ∧
  (OracleGame.Ladder.Prob (one v) → M.Position J (put v) (one v) → M.GoodAt J c (put v) (one v)) ∧
  (OracleGame.Ladder.Prob (two v) → M.Select (put v) (two v) → M.GoodTurn (put v) (two v))

def screen (c y : ℚ) : Test (clean J c y) :=
  let U := data J
  let t : Pipe (put (α:=α) (β':=β')) := Pipe.var (ι:=Key α β') (.inr none)
  (Pipe.zero.lt (Pipe.lit c)).and ((Pipe.zero.lt U.depth).and ((Pipe.zero.lt U.pad).and
    (((U.first.sq.add U.second.sq).lt (Pipe.lit c).sq).and (((Pipe.lit y).lt (reward U J c)).and
     ((ordinary U J c t (ρ:=one) (fun i => Pipe.var (ι:=Key α β') (.inr (some i)))).and
       (turn U t (σ:=two) (fun i => Pipe.var (ι:=Key α β') (.inr (some (.inl i))))))))))

def accept (c y : ℚ) (n : ℕ) (d : Slot α β' → ℚ) := (screen J c y).sweep n d
end Probe

end PL01.Family.Coin.Noise.Compute
