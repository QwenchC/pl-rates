import Papers.BerylMemo
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}
namespace Outer
variable {c : ℝ} {J : Finset ℚ} {i : ℚ} {A : Plan}

def scan (J : Finset ℚ) (G : ℚ → Prop) [DecidablePred G] {P : (ι → ℝ) → ℚ → Prop}
    (T : ∀ i,Test (fun x => ¬P x i)) :
    Test (fun x => ¬∀ i,uses J i → G i → P x i) :=
  (Test.any (fun i : ↥(pick J) => (Test.known (ι:=ι) (G i.val)).and (T i.val))).cast (by
    intro x
    push Not
    constructor
    · rintro ⟨i,h₀,h₁⟩
      exact ⟨i,mem.mp i.property,h₀,h₁⟩
    rintro ⟨i,hi,h₀,h₁⟩
    exact ⟨⟨i,mem.mpr hi⟩,h₀,h₁⟩)

def eyes (J : Finset ℚ) {P : (ι → ℝ) → ℚ → Prop} (T : ∀ i,Test (fun x => ¬P x i)) :
    Test (fun x => ¬∀ i,uses J i → 0< i → P x i) := scan J (fun i => 0< i) T
def tips (J : Finset ℚ) {P : (ι → ℝ) → ℚ → Prop} (T : ∀ i,Test (fun x => ¬P x i)) :
    Test (fun x => ¬∀ i,uses J i → i∈Set.Ioo (0:ℚ) 1 → P x i) := scan J (fun i => i∈Set.Ioo 0 1) T

@[macro_inline] def pair {f g : (ι → ℝ) → Row} (F : Record f) (G : Record g) (i j : ℚ) :
    Test (fun x => ¬Cross i j (f x) (g x)) :=
  let y := Pipe.one.add (Pipe.lit (ι:=ι) j)
  ((((G.p.sub F.p).add G.r.sq).sub (F.r.mul G.r)).add
    ((y.mul (Pipe.lit (j-i))).mul G.e)).nle (y.mul (F.l.sub G.l))

variable (p J)
def checks₁ : Test (fun w : Sign J → ℝ =>
    ¬(0≤(read p w).fee ∧ 0≤(read p w).α ∧ 0≤(read p w).root ∧
    (read p w).root^4≤(read p w).T ∧
    (read p w).U^2+(read p w).Xc^2≤(p:ℝ)^2)) :=
  let f := global_entry p J
  let h := ((f 0).sq.sq).cast (g:=fun w => (read p w).root^4) fun _ => (pow_mul _ 2 2).symm
  Test.split (Pipe.zero.nle (f 2)) (Test.split (Pipe.zero.nle (f 3)) (Test.split
    (Pipe.zero.nle (f 0)) (Test.split (h.nle (f 1))
    (((f 4).sq.add (f 5).sq).nle (Pipe.lit p).sq))))

def positive : Test (fun w : Sign J → ℝ =>
    ¬∀ i,uses J i → 0< i → 0≤((read p w).row i).l ∧ 0≤((read p w).row i).r ∧
      0≤((read p w).row i).e) :=
  eyes J fun i =>
    let t := ord p J i
    Test.split (Pipe.zero.nle t.l) (Test.split (Pipe.zero.nle t.r) (Pipe.zero.nle t.e))

def tests : Test (fun w : Sign J → ℝ => ¬∀ i,uses J i → 0< i →
    Target p (read p w).Xc (read p w).α i ((read p w).row i)) :=
  eyes J fun i =>
    let t := ord p J i
    let x := Pipe.lit (ι:=Sign J) i
    let y := Pipe.lit (ι:=Sign J) p
    let a := global_entry p J 3
    let b := global_entry p J 5
    let lhs := (Pipe.coef.mul Pipe.x).mul (((y.mul Pipe.y).add ((x.mul b).mul Pipe.x)).sub
      (y.mul (Pipe.y.sq.add (x.sq.mul Pipe.x.sq)).sqrt))
    lhs.nle ((t.p.add (Pipe.beta.mul t.r.sq)).add (x.mul a))

def crosses : Test (fun w : Sign J → ℝ => ¬∀ i,uses J i → 0< i → ∀ j,uses J j → 0<j →
    Cross i j ((read p w).row i) ((read p w).row j)) :=
  eyes J fun i => eyes J fun j => pair (ord p J i) (ord p J j) i j

def arrows : Test (fun w : Sign J → ℝ => ¬∀ i,uses J i → 0< i →
    Cross 0 i (read p w).far ((read p w).row i)) :=
  eyes J fun i => pair (far p J) (ord p J i) 0 i
end Outer

end PL01.Family.Coin.Noise.Compute
