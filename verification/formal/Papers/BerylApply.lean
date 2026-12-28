import Papers.BerylSweep
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}

namespace Pipe
variable [Fintype κ₀]
@[macro_inline] def average {ρ f : (ι → ℝ) → κ₀ → ℝ}
    (h : ∀ i, Pipe (fun x => ρ x i)) (p : ∀ i, Pipe (fun x => f x i)) :
    Pipe (fun x => OracleGame.Ladder.avg (ρ x) (f x)) := Pipe.sum fun i => (h i).mul (p i)
end Pipe

namespace Test
variable [Fintype κ₀] {ρ : (ι → ℝ) → κ₀ → ℝ}
@[macro_inline] def unit (p : ∀ i,Pipe (fun x => ρ x i)) :
    Test (fun x => ¬OracleGame.Ladder.Prob (ρ x)) :=
  (Test.split (P:=fun x => ∀ i,0≤ρ x i) (Q:=fun x => ∑ i,ρ x i=1)
    (Test.violation (fun i => Pipe.zero.nle (p i)))
    ((Pipe.sum p).ne Pipe.one)).cast fun _ => Iff.rfl
end Test

namespace Probe
variable {α β' : Type} [Fintype α] [Fintype β']
structure Data (M : (ι → ℝ) → Book α β') where
  l : ∀ i,Pipe (fun x => (M x).L i)
  p : ∀ i,Pipe (fun x => (M x).P i)
  r : ∀ i,Pipe (fun x => (M x).R i)
  time : ∀ i,Pipe (fun x => (M x).time i)
  cost : Pipe (fun x => (M x).α)
  first : Pipe (fun x => (M x).U)
  second : Pipe (fun x => (M x).x)
  depth : Pipe (fun x => (M x).depth)
  pad : Pipe (fun x => (M x).pad)

variable {M : (ι → ℝ) → Book α β'} (U : Data M)
variable {ρ : (ι → ℝ) → α ⊕ β' → ℝ} {b : (ι → ℝ) → ℝ}

@[macro_inline] def ax (hb : Pipe b) (i : α ⊕ β') :
    Pipe (fun x => (M x).ax (b x) i) :=
  (U.l i).add (hb.mul (U.p i))

@[macro_inline] def idx (J : Chart α β') (i : α ⊕ β') :
    Pipe (ι:=ι) (fun _ => J.idx i) :=
  match i with
  | .inl _ => Pipe.zero
  | .inr j => Pipe.lit (J.loc j)

@[macro_inline] def inner (hb : Pipe b) (h : ∀ i, Pipe (fun x => ρ x i)) :
    Pipe (fun x => (M x).innerCost (b x) (ρ x)) :=
  (Pipe.average h (ax U hb)).add (hb.mul (Pipe.average h U.r).sq).half

@[macro_inline] def value (hb : Pipe b) (i : α ⊕ β') :
    Pipe (fun x => (M x).value (b x) i) :=
  (ax U hb i).add (hb.mul (U.r i).sq).half

@[macro_inline] def bar (hb : Pipe b) (c : ℚ) :
    Pipe (fun x => (M x).barrier c (b x)) :=
  let j := Pipe.one.sub hb
  (Pipe.coef.mul Pipe.x).mul ((((hb.mul (Pipe.lit c)).mul Pipe.y).add
    ((j.mul U.second).mul Pipe.x)).sub
    ((Pipe.lit c).mul ((hb.sq.mul Pipe.y.sq).add (j.sq.mul Pipe.x.sq)).sqrt))

@[macro_inline] def mix (J : Chart α β') (hb : Pipe b) (i : β') :
    Pipe (fun x => (M x).mixValue J (b x) i) :=
  let z := hb.mul (Pipe.lit (J.loc i))
  let t := z.bot (Pipe.one.sub hb)
  (z.mul (((z.sub t).mul (ax U hb J.B)).add (t.mul (ax U hb (.inr i))))).add
    (hb.mul (t.mul (U.r (.inr i))).sq).half
end Probe

end PL01.Family.Coin.Noise.Compute
