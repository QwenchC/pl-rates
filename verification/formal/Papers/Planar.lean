import Papers.Resisting
/-! Paper III. Coordinate conditions for the first two paths, plus an explicit third path. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.TwoQuery.Planar
open Interp
variable {a b p z x y h R r w v t u q k : ℝ} {X Y : ℝ → Space}


def point (x y z : ℝ) : Space := !₂[x,y,z]
def cost (a v : ℝ) := v^2/(2*a)
def cut (a R r h x y z w : ℝ) (i : Fin 3) (P : Space) : ℝ :=
  ![cost a R + (P 0+1),cost a r+x*(P 0+h+x)+y*(P 1+y),cost a w+z*(P 2+z)] i
def good (a R r h x y z w : ℝ) (t : ℝ) (P : Space) : Prop :=
  ∀ i, cut a R r h x y z w i P ≤ cost a t
def fast (a R : ℝ) (X : ℝ → Space) : Prop :=
  ∀ u ∈ Icc 0 R, ∀ v ∈ Icc 0 R, ‖X u-X v‖ ≤ |u-v|/a

structure Base (a R r h x y z w : ℝ) (X Y : ℝ → Space) : Prop where
  Rpos : 0 ≤ R
  rpos : 0 ≤ r
  side : y≠0 ∨ 0<x
  tipX : X R = point (-1) 0 0
  tipY : Y r = point (-h-x) (-y) 0
  fst : fast a R X
  snd : fast a r Y
  capX : ∀ t ∈ Icc 0 R, good a R r h x y z w t (X t)
  capY : ∀ t ∈ Icc 0 r, good a R r h x y z w t (Y t)

lemma good_iff {P : Space} :
    good a R r h x y z w t P ↔
      cost a R + (P 0+1) ≤ cost a t ∧
      cost a r+x*(P 0+h+x)+y*(P 1+y) ≤ cost a t ∧
      cost a w+z*(P 2+z) ≤ cost a t := by
  constructor
  · intro H;exact ⟨H 0,H 1,H 2⟩
  intro H i
  fin_cases i
  · exact H.1
  · exact H.2.1
  · exact H.2.2

lemma point_axis : point x y z = x • ax 0 + y • ax 1 + z • ax 2 := by
  ext i
  fin_cases i <;> simp [point,ax]

lemma cost_nn (ha : 0<a) (v : ℝ) : 0 ≤ cost a v := by unfold cost; positivity
lemma cost_mono (ha : 0<a) (hu : 0 ≤ u) (hv : u ≤ v) : cost a u ≤ cost a v :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hu hv _) (by positivity)
lemma axis_norm (i : Fin 3) : ‖ax i‖=1 := ax.norm_eq_one i

def finalPath (a u v w z t : ℝ) := point u v (-z+(t-w)/a)

lemma last_speed (ha : 0<a) : fast a w (finalPath a u v w z) := by
  intro t _ b _
  have he : finalPath a u v w z t-finalPath a u v w z b=( (t-b)/a ) • ax 2 := by
    rw [finalPath,finalPath,point_axis,point_axis]
    module
  rw [he,norm_smul,axis_norm,Real.norm_eq_abs,mul_one,abs_div,abs_of_pos ha]

lemma last_safe (ha : 0<a) (hw : w ≤ z) (ht : t ≤ w) :
    cost a w+z*((finalPath a u v w z t) 2+z) ≤ cost a t := by
  change cost a w+z*(-z+(t-w)/a+z) ≤ _
  unfold cost
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr ht)]

lemma last_place (hxy : y≠0 ∨ 0<x) (a R r h : ℝ) :
    ∃ u v : ℝ,cost a R+(u+1) ≤ 0 ∧ cost a r+x*(u+h+x)+y*(v+y) ≤ 0 := by
  by_cases hy : y=0
  · have hx := hxy.resolve_left (not_not.mpr hy)
    let u := min (-cost a R-1) (-cost a r/x-h-x)
    refine ⟨u,0,by linarith [show u ≤ -cost a R-1 from min_le_left _ _],?_⟩
    have he : (u+h+x)*x ≤ -cost a r := (le_div_iff₀ hx).mp (by
      linarith [show u ≤ -cost a r/x-h-x from min_le_right _ _])
    rw [hy,zero_mul]
    linarith
  let u := -cost a R-1
  refine ⟨u,(-cost a r-x*(u+h+x))/y-y,by dsimp [u];linarith,?_⟩
  rw [sub_add_cancel,mul_div_cancel₀ _ hy]
  linarith

end PL01.Family.TwoQuery.Planar
