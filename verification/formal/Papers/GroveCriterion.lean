import Papers.GroveImport
import Papers.GroveLinearRow
import Papers.CedarLoad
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

def packet (A : Grid) (j w s x : ℕ) :=
  A.unpack j w s x+(A.bias A.n-A.bias j)

def gt (A : Grid) (X : Box) := X.ok && decide (0<positive A X)
def lt (A : Grid) (X : Box) := X.ok && decide (0< negative A X)
def Rise (v : ℝ → ℝ) (s : ℝ) := 0≤v 0 → HasDerivAt v 0 0 → 0≤v s

lemma Holds.gt (H : Holds A z X v) (h : Plane.gt A X=true) (ht : |t|≤1) : 0<v t := by
  simp only [Plane.gt,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨M,m⟩ := H.disk h.1
  have he : ‖(t:ℂ)‖≤1 := by simpa
  have hp := (m.fits _ he).pos_re ⟨m.room,m.hz,he⟩ h.2
  rwa [m.onReal _ ht,Complex.ofReal_re] at hp

lemma Holds.lt (H : Holds A z X v) (h : Plane.lt A X=true) (ht : |t|≤1) : v t<0 := by
  simp only [Plane.lt,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨M,m⟩ := H.disk h.1
  have he : ‖(t:ℂ)‖≤1 := by simpa
  have hp := (m.fits _ he).neg_re ⟨m.room,m.hz,he⟩ h.2
  rwa [m.onReal _ ht,Complex.ofReal_re] at hp

lemma Holds.rat (S : Zone A z) (i j : ℕ) :
    Holds A z (Plane.rat A i j) (fun _ => (i:ℝ)/j) :=
  Holds.lift (M:=fun _ => ((i:ℝ)/j:ℝ)) S (fun _ hx => (S.frame hx).fraction i j)

lemma Holds.quot (S : Zone A z) (H : Holds A z X v) (K : Holds A z Y w) (p : ℕ) :
    Holds A z (Plane.quot A X Y (seed A p 0)) (fun t => v t/w t) :=
  Holds.lift (M:=fun t => H.choose t/K.choose t) S
    (fun _ hx => (H.link S hx).quot (K.link S hx) (safe_seed S.toRoom p 0 _ _))

lemma Holds.rise {b h : ℝ} (H : Holds A z X (fun t => v (b+h*t)))
    (he : Plane.gt A X=true ∨ b=0 ∧ upward A X=true) (ht : |t|≤1) :
    Rise v (b+h*t) := by
  intro h₀ hd
  rcases he with he|⟨rfl,he⟩
  · exact (H.gt he ht).le
  obtain ⟨_,m⟩ := H.disk (show X.ok=true by unfold upward at he; simp only [Bool.and_eq_true] at he; exact he.1)
  have hi : HasDerivAt (fun t => 0+h*t) h (0:ℝ) := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul h
  have hj : HasDerivAt v 0 (0+h*(0:ℝ)) := by simpa
  have hh : HasDerivAt (fun t => v (0+h*t)) 0 0 := by simpa using! hj.comp 0 hi
  exact (show 0≤v (0+h*0) by simpa).trans (m.minimum he hh ht)

end PL01.Family.TwoQuery.Slate.Plane
