import Papers.GroveSpan
import Papers.GroveRange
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

def plug {T : Type} (V : ℕ → T) (r a b : T) (i : ℕ) : T :=
  if i=7 then r else if i=8 then a else if i=9 then b else V i
def Flat (A : Grid) (z : ℂ) (V : ℕ → Box) (W : ℕ → ℝ) :=
  ∀ i,Holds A z (V i) (fun _ => W i)

lemma Flat.plug_in {ζ : ℝ → ℝ} (H : Flat A z V W)
    (hx : Holds A z X v) (hy : Holds A z Y w) (hz : Holds A z Z ζ) (i : ℕ) :
    Holds A z (plug V X Y Z i) (fun t => plug W (v t) (w t) (ζ t) i) := by
  unfold plug
  split_ifs
  · exact hx
  · exact hy
  · exact hz
  · exact H i

lemma Flat.expr (H : Flat A z V W) (S : Zone A z) (G : Supply) (e : Expr) :
    Holds A z (check A G V e) (fun _ => e.real W) :=
  checked S e G (W:=fun _ => W) H

def probe (A : Grid) := mul A (rat A 1 512) (axis A)
def micro (s : ℝ) : ℝ := (1/512)*s
lemma Zone.probe (S : Zone A z) : Holds A z (Plane.probe A) micro := by
  have h := Holds.mul S (Holds.rat S 1 512) S.axis
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at h
  exact h

def tangent (E : Expr) (W : ℕ → ℝ) (a : ℝ) :=
  deriv (fun s => E.real (plug W (micro s) a 0)) 0
def trial (A : Grid) (E : Expr) (V : ℕ → Box) (G : Supply) (k : ℕ) :=
  slopeBox A (check A G (plug V (probe A) (rat A k 1) (rat A 0 1)) E)
lemma Flat.trial (H : Flat A z V W) (S : Zone A z) (G : Supply) (e : Expr) (k : ℕ) :
    Holds A z (Plane.trial A e V G k) (fun _ => tangent e W k) := by
  have hp := H.plug_in S.probe (Holds.rat S k 1) (Holds.rat S 0 1)
  simp only [Nat.cast_one,Nat.cast_zero,div_one] at hp
  exact Holds.derivative S (checked S e G (W:=fun t => plug W (micro t) k 0) hp)

end PL01.Family.TwoQuery.Slate.Plane
