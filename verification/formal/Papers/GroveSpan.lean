import Papers.GroveLogic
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

def steps := 16384
def atTick (i : ℕ) : ℝ := i/(steps:ℝ)
def offset (i j : ℕ) := if i=0 then 0 else i+j
def radius (i j : ℕ) := if i=0 then 2*j else j-i
def unit (i : ℕ) : ℝ := i/32768
def band (i j : ℕ) (s : ℝ) : ℝ :=
  unit (offset i j)+unit (radius i j)*s

lemma band_hits (hij : i<j) (hs : s∈Icc (atTick i) (atTick j)) :
    ∃ t, |t|≤1 ∧ s=band i j t := by
  let a := unit (offset i j)
  let b := unit (radius i j)
  have hb : 0<b := by
    unfold b radius unit
    split
    · have : 0<j := by omega
      positivity
    have : 0<j-i := by omega
    positivity
  refine ⟨(s-a)/b,?_,by change s=a+b*((s-a)/b);rw [mul_div_cancel₀ _ hb.ne'];ring⟩
  rw [abs_le,le_div_iff₀ hb,div_le_iff₀ hb]
  rcases hs with ⟨hs,ht⟩
  simp only [atTick,steps] at hs ht
  norm_num at hs ht
  have hle : i≤j := hij.le
  dsimp only [a,b,unit,offset,radius]
  split
  · subst i;norm_num at *;constructor <;> linarith
  rw [Nat.cast_add,Nat.cast_sub hle]
  constructor <;> linarith

def along (A : Grid) (i j : ℕ) :=
  add A (rat A (offset i j) 32768) (mul A (rat A (radius i j) 32768) (axis A))

lemma Zone.along (S : Zone A z) (i j : ℕ) :
    Holds A z (Plane.along A i j) (band i j) := by
  have h := Holds.add S (Holds.rat S (offset i j) 32768)
    (Holds.mul S (Holds.rat S (radius i j) 32768) S.axis)
  norm_num only [Nat.cast_ofNat] at h
  exact h

structure Part where
  stop : ℕ
  hints : Supply

def splitTest (p : ℕ → Part → Bool) : ℕ → List Part → Bool
  | i,[] => decide (i=steps)
  | i,h::t => decide (i<h.stop) && p i h && splitTest p h.stop t

lemma splitTest.cover {p : ℕ → Part → Bool} {L : List Part}
    (h : splitTest p i L=true) (hs : s∈Icc (atTick i) 1) (hi : i< steps) :
    ∃ j e, p j e=true ∧ ∃ t, |t|≤1 ∧ s=band j e.stop t := by
  induction L generalizing i with
  | nil => simp only [splitTest,decide_eq_true_eq] at h;omega
  | cons a L ih =>
    simp only [splitTest,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases he : s≤atTick a.stop
    · exact ⟨i,a,h.1.2,band_hits h.1.1 ⟨hs.1,he⟩⟩
    apply ih h.2 ⟨(lt_of_not_ge he).le,hs.2⟩
    by_contra! hn
    have : (steps:ℝ)≤a.stop := by exact_mod_cast hn
    have ht : 1≤atTick a.stop := (one_le_div (by norm_num [steps] : 0<(steps:ℝ))).mpr this
    exact he (hs.2.trans ht)

end PL01.Family.TwoQuery.Slate.Plane
