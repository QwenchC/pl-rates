import Papers.BerylApply
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}
open OracleGame.Ladder (Prob)
namespace Probe
variable {α β' : Type} [Fintype α] [Fintype β']
variable {M : (ι → ℝ) → Book α β'} (U : Data M)
variable {ρ : (ι → ℝ) → α ⊕ β' → ℝ} {σ : (ι → ℝ) → α → ℝ} {b : (ι → ℝ) → ℝ}

@[macro_inline] def bad (J : Chart α β') (hb : Pipe b) (h : ∀ i, Pipe (fun x => ρ x i)) :
    Test (fun x => ¬(M x).Position J (b x) (ρ x)) :=
  let k := inner U hb h
  Test.split ((hb.mul (Pipe.one.add (Pipe.average h (idx J)))).nle Pipe.one)
    (Test.split
      (Test.violation fun i => k.nle (value U hb (.inl i)))
      (Test.violation fun i => (((hb.mul (Pipe.lit (J.loc i))).sq).mul k).nle (mix U J hb i)))

@[macro_inline] def ordinary (J : Chart α β') (hc : ℚ) (hb : Pipe b)
    (h : ∀ i, Pipe (fun x => ρ x i)) :
    Test (fun x => Prob (ρ x) → (M x).Position J (b x) (ρ x) → (M x).GoodAt J hc (b x) (ρ x)) :=
  Test.implies (Test.unit h) (Test.implies (bad U J hb h)
    ((bar U hb hc).lt ((hb.mul (((Pipe.average h U.p).add (Pipe.beta.mul (Pipe.average h U.r).sq)).add
      (U.cost.mul (Pipe.average h (idx J))))).add U.pad)))

@[macro_inline] def motion (hb : Pipe b) (h : ∀ i, Pipe (fun x => σ x i)) (i : α) :
    Pipe (fun x => (M x).motion (b x) (σ x) i) :=
  ((Pipe.one.sub hb).mul (((U.l (.inl i)).add (U.p (.inl i))).add
    ((Pipe.average h (fun j => U.r (.inl j))).mul (U.r (.inl i))))).add (hb.mul (U.time i))

@[macro_inline] def turn (hb : Pipe b) (h : ∀ i, Pipe (fun x => σ x i)) :
    Test (fun x => Prob (σ x) → (M x).Select (b x) (σ x) → (M x).GoodTurn (b x) (σ x)) :=
  let m := motion U hb h
  let k := Pipe.average h m
  Test.implies (Test.unit h) (Test.implies
    (Test.violation fun i => k.nle (m i))
    ((Pipe.zero.lt (((Pipe.average h (fun j => U.p (.inl j))).add
      (Pipe.beta.mul (Pipe.average h (fun j => U.r (.inl j))).sq)).add U.pad)).and
      ((U.depth.mul (Pipe.one.sub hb)).lt
        (((Pipe.average h U.time).mul (Pipe.one.sub hb)).add (Pipe.mass.mul hb)))))

@[macro_inline] def reward (J : Chart α β') (c : ℚ) :
    Pipe (fun x => (M x).reward c J) :=
  (((((Pipe.ell.mul U.depth.sqrt).sub ((U.l J.B).add (Pipe.two.mul U.pad))).sub
    ((Pipe.two.mul Pipe.coef).mul (U.cost.add U.pad))).add (Pipe.em.mul (U.first.add (Pipe.lit c)))).add
    (Pipe.en.mul U.second))
end Probe

end PL01.Family.Coin.Noise.Compute
