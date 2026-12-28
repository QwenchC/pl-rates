import Papers.GroveSlots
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
variable {V : ℕ → Box} {W : ℕ → ℝ} {E : Expr} {ρ μ ξ : ℝ}

structure Choice where
  num : ℕ
  den : ℕ
  base : Supply
  pert : Supply
  inverse : ℕ

def first (A : Grid) (E : Expr) (V : ℕ → Box) (c : Choice) :=
  trial A E V c.base 0
def diff (A : Grid) (E : Expr) (V : ℕ → Box) (c : Choice) :=
  sub A (trial A E V c.pert 1) (first A E V c)
def choice (A : Grid) (E : Expr) (V : ℕ → Box) (auto : Bool) (c : Choice) :=
  if auto then
    quot A (sub A (rat A 0 1) (first A E V c)) (diff A E V c) (seed A c.inverse 0)
  else rat A c.num c.den
def valid (A : Grid) (E : Expr) (V : ℕ → Box) (auto : Bool) (c : Choice) :=
  !auto || gt A (diff A E V c) || lt A (diff A E V c)
def Balanced (E : Expr) (W : ℕ → ℝ) (a : ℝ) :=
  tangent E W 1-tangent E W 0≠0 ∧
  a=(0-tangent E W 0)/(tangent E W 1-tangent E W 0)

lemma Flat.slope (H : Flat A z V W) (S : Zone A z) (c : Choice) {auto : Bool}
    (hv : valid A E V auto c=true) :
    ∃ a,Holds A z (choice A E V auto c) (fun _ => a) ∧
      (auto=true → Balanced E W a) ∧ (auto=false → 0≤a) := by
  cases auto with
  | false =>
    exact ⟨(c.num:ℝ)/c.den,Holds.rat S _ _,by simp,fun _ => by positivity⟩
  | true =>
    have h₀ := H.trial S c.base E 0
    have h₁ := H.trial S c.pert E 1
    have hx := Holds.rat S 0 1
    simp only [Nat.cast_zero,Nat.cast_one,div_one] at h₀ h₁ hx
    have hd := Holds.sub S h₁ h₀
    refine ⟨_,Holds.quot S (Holds.sub S hx h₀) hd c.inverse,fun _ => ⟨?_,rfl⟩,by simp⟩
    simp only [valid,Bool.not_true,Bool.false_or,Bool.or_eq_true] at hv
    rcases hv with hp|hn
    · exact (hd.gt hp (by simp : |(0:ℝ)|≤1)).ne'
    exact (hd.lt hn (by simp : |(0:ℝ)|≤1)).ne

end PL01.Family.TwoQuery.Slate.Plane
