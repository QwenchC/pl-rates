import Family.OInduct
/-! Extending a hidden axis preserves every compatible past reply. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

variable {ε s t T : ℝ} {x y Y : E} {S : Set (E × ℝ)} {Z : ℝ → E}
variable {A C : Axis E ε}

/-- Radius of the slab on which one layer has the same oracle as its predecessor. -/
def margin (G T : ℝ) := (G-T)/4

structure Patch (A C : Axis E ε) (s T : ℝ) (Z : ℝ → E) : Prop
    extends Segment ε s T Z where
  cap : T ≤ A.G
  move : ∀ t ∈ Icc s T, ∃ d r : ℝ,
    0 ≤ d ∧ d ≤ ε*A.G ∧ 0 ≤ r ∧ r ≤ C.G ∧
    ⟪C.e,Z t⟫=r ∧ Z t-Z T=d • A.e+r • C.e ∧
    ht ε T-ht ε t+ε*(d^2+r^2)+margin A.G T*(d+r) ≤ A.G*d

def response (f : Smooth E) (x : E) : ℝ × E := (f.f x,f.g x)

namespace Patch
variable (P : Patch A C s T Z) (B : Ready A T (Z T) S) (hor : ∀ u ∈ S, ⟪C.e,u.1⟫=0)
include P

omit [CompleteSpace E] in
lemma last_le : ∀ t ∈ Icc s T, ⟪C.e,Z t⟫ ≤ C.G := by
  intro t h
  obtain ⟨d,r,_,_,_,hr,e,_⟩ := P.move t h
  exact e.le.trans hr

include B hor
omit [CompleteSpace E] in
lemma protected_support (hx : |⟪A.e,x⟫| ≤ margin A.G T) (hy : |⟪C.e,x⟫| ≤ margin A.G T)
    {u : E × ℝ} (hu : u ∈ S) (h : Touch S u (x-u.1)) :
    Touch (C.extend (S ∪ graphArc ε s T Z)) u (x-u.1) := by
  apply C.push
  rintro w (hw|⟨t,ht',rfl⟩)
  · rw [C.zero (hor _ hw),add_zero]
    exact touch_iff.mp h _ hw
  obtain ⟨d,r,hd,hd',hr,hr',ec,ez,hi⟩ := P.move t ht'
  have h1 := B.slack u hu _ h
  have h2 := A.level.hides (B.last_le _ hu) hd hd'
  rw [A.gap_eq,B.end_pt] at h1
  have h3 : C.φ (Z t) ≤ ε*r^2 := by rw [Axis.φ,ec];exact C.level.low hr hr'
  have h4 : ⟪x-u.1,Z t-Z T⟫ ≤ (margin A.G T-⟪A.e,u.1⟫)*d+margin A.G T*r := by
    rw [ez,inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_comm A.e,
      real_inner_comm C.e,inner_sub_right,inner_sub_right,hor _ hu]
    linarith only [mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hx) hd,
      mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) hy) hr]
  change u.2+⟪x-u.1,Z t-u.1⟫+C.φ (Z t) ≤ ht ε t
  rw [show Z t-u.1=Z t-Z T+(Z T-u.1) by abel,inner_add_right]
  linarith only [hi,h1,h2,h3,h4]

variable [FiniteDimensional ℝ E]
lemma identical (hx : |⟪A.e,x⟫| ≤ margin A.G T) (hy : |⟪C.e,x⟫| ≤ margin A.G T) :
    response (P.toSegment.extend B.toBundle C hor).fn x = response B.fn x := by
  let u := B.model.pt x
  have hu : u ∈ S := B.model.mem x
  have hs := P.protected_support B hor hx hy hu (B.support x)
  let D := P.toSegment.extend B.toBundle C hor
  have hm : u ∈ D.model.S := C.includes (S:=S ∪ graphArc ε s T Z) (Or.inl hu)
  have hh := D.model.hit x hm (touch_support.mp hs)
  exact Prod.ext hh.2 hh.1

omit [CompleteSpace E] in
lemma ready (h : ⟪C.e,Z s⟫=C.G) : Ready C s (Z s) (C.extend (S ∪ graphArc ε s T Z)) :=
  P.toSegment.ready B.toBundle C hor h P.last_le

end Patch
