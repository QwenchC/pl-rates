import Papers.BerylCheck
open Real Set Filter Finset
open scoped Topology
namespace PL01.Family.Coin.Noise.Compute
open OracleGame.Micro (net net_le)
variable {ι κ₀ : Type} {n m : ℕ} {x y z : ℝ} {p q : ℚ}
namespace Outer
variable {c : ℝ} {J : Finset ℚ} {i : ℚ} {A : Plan}

variable (p J)
def first : Test (fun w : Sign J → ℝ => ¬∀ i,uses J i → i∈Set.Ioo (0:ℚ) 1 →
      0≤((read p w).turn i).r) :=
  tips J fun i => Pipe.zero.nle (local_entry p J i 6)

def second : Test (fun w : Sign J → ℝ => ¬∀ i,uses J i → i∈Set.Ioo (0:ℚ) 1 →
      κ*(read p w).T*(1-i:ℝ)≤((read p w).turn i).b) :=
  tips J fun i =>
    ((Pipe.kappa.mul (global_entry p J 1)).mul (Pipe.one.sub (Pipe.lit i))).nle (local_entry p J i 5)
def third : Test (fun w : Sign J → ℝ => ¬∀ i,uses J i → i∈Set.Ioo (0:ℚ) 1 →
      (i:ℝ)*((read p w).turn i).b+((read p w).turn i).r^2/2≤((read p w).turn i).k) :=
  tips J fun i =>
    let f := local_entry p J i
    (((Pipe.lit i).mul (f 5)).add (f 6).sq.half).nle (f 4)

def fourth : Test (fun w : Sign J → ℝ => ¬∀ i,uses J i → i∈Set.Ioo (0:ℚ) 1 →
    ∀ j,uses J j → j∈Set.Ioo (0:ℚ) 1 →
    ((read p w).turn j).k+(((read p w).turn j).r-((read p w).turn i).r)^2/2 ≤
      ((read p w).turn i).k+((read p w).turn i).b*((j:ℝ)-i)) :=
  tips J fun i => tips J fun j =>
    let a := local_entry p J i
    let b := local_entry p J j
    ((b 4).add ((b 6).sub (a 6)).sq.half).nle
      ((a 4).add ((a 5).mul ((Pipe.lit j).sub (Pipe.lit i))))

def fifth : Test (fun w : Sign J → ℝ => ¬∀ i,uses J i → i∈Set.Ioo (0:ℚ) 1 →
    0≤((read p w).bend i).l) :=
  tips J fun i => Pipe.zero.nle (bend p J i).l
def sixth : Test (fun w : Sign J → ℝ => ¬∀ i,uses J i → i∈Set.Ioo (0:ℚ) 1 →
    ∀ j,uses J j → 0<j → Cross 0 j ((read p w).bend i) ((read p w).row j)) :=
  tips J fun i => eyes J fun j => pair (bend p J i) (ord p J j) 0 j

def reject : Test (fun w : Sign J → ℝ => ¬ Part p J (read p w)) :=
  (Test.split (checks₁ p J) (Test.split (positive p J) (Test.split (tests p J)
    (Test.split (crosses p J) (Test.split (arrows p J) (Test.split (first p J)
    (Test.split (second p J) (Test.split (third p J) (Test.split (fourth p J)
    (Test.split (fifth p J) (sixth p J))))))))))).cast (by
    intro x
    apply not_congr
    constructor
    · rintro ⟨⟨a,b,c,d,e⟩,f,g,h,i,j,k,l,m,n,o⟩
      exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
    rintro ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o⟩
    exact ⟨⟨a,b,c,d,e⟩,f,g,h,i,j,k,l,m,n,o⟩)

def screen (q : ℚ) : Test (fun w : Sign J → ℝ => Part p J (read p w) → score p (read p w)<q) :=
  Test.implies (reject p J) ((revenue p J).lt (Pipe.lit q))

def run (q : ℚ) (n : ℕ) := (screen p J q).sweep n Empty.elim
end Outer

end PL01.Family.Coin.Noise.Compute
