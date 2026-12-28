import Papers.GroveCriterion
open Finset
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Plane
variable {A : Grid} {d n i j k : ℕ} {F G J : ℕ → ℤ} {x y z f g α β : ℂ}
set_option maxRecDepth 4000
variable {X Y Z : Box}
open Set Filter Metric
open scoped Topology
variable {B : Grid} {D : Patch B} {P : System} {s t u : ℝ}
  {M N : ℂ → ℂ} {v w : ℝ → ℝ} {e : Expr}

inductive Claim where
  | pos (i : ℕ)
  | neg (i : ℕ)
  | bend (i : ℕ)
  | both (a b : Claim)
  | either (a b : Claim)

def Claim.test (A : Grid) (X : ℕ → Box) (zero : Bool) : Claim → Bool
  | .pos i => gt A (X i)
  | .neg i => lt A (X i)
  | .bend i => gt A (X i) || (zero && upward A (X i))
  | .both a b => a.test A X zero && b.test A X zero
  | .either a b => a.test A X zero || b.test A X zero

def Claim.read (u : ℕ → ℝ → ℝ) (t : ℝ) : Claim → Prop
  | .pos i => 0<u i t
  | .neg i => u i t<0
  | .bend i => Rise (u i) t
  | .both a b => a.read u t ∧ b.read u t
  | .either a b => a.read u t ∨ b.read u t

lemma Claim.sound {X : ℕ → Box} {f : ℕ → ℝ → ℝ} {b h : ℝ} {zero : Bool}
    (H : ∀ i,Holds A z (X i) (fun t => f i (b+h*t))) (hz : zero=true → b=0)
    (ht : |t|≤1) (c : Claim) (hc : c.test A X zero=true) : c.read f (b+h*t) := by
  induction c with
  | pos i => exact (H i).gt hc ht
  | neg i => exact (H i).lt hc ht
  | bend i =>
    simp only [test,Bool.or_eq_true,Bool.and_eq_true] at hc
    exact (H i).rise (hc.imp_right (And.imp_left hz)) ht
  | both a b ha hb =>
    simp only [test,Bool.and_eq_true] at hc
    exact And.intro (ha hc.1) (hb hc.2)
  | either a b ha hb =>
    simp only [test,Bool.or_eq_true] at hc
    exact hc.imp ha hb

end PL01.Family.TwoQuery.Slate.Plane
