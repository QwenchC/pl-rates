import Papers.FreeEndpoints
/-! Move the quadratic wall to an origin shared by all sites. Zero-duration tests are independent. -/
open Real Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace PL01.Family.RealSigns.Charts
open Interp Interp.Billiard
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type} {a l h T u t s v : ℝ} {D : ι → Site E} {i j : ι} {x y : E}

def validTime (r : ℝ) := if 0<r then r else 1
lemma positive_time (r : ℝ) : 0<validTime r := by unfold validTime;split <;> first | assumption | norm_num

def make (a l : ℝ) (hl : 0≤l) (ha : l<a) (D : ι → Site E) (i : ι) (x : E) :
    Arena E ι where
  a := a
  l := l
  T := validTime ((D i).radius a)
  x := x
  y := (D i).y
  c j := (D j).g-l • (D j).y
  d j := (D j).test (-l) 0
  hl := hl
  ha := ha
  ht := positive_time _

lemma make_wall (hl : 0≤l) (ha : l<a) (D : ι → Site E) (i j : ι) (x y : E) (t : ℝ) :
    (make a l hl ha D i x).slack j t y ≤ 0 ↔ (D j).test (-l) y ≤ a*t^2/2 := by
  simp only [Arena.slack,make,Site.test,inner_sub_left,inner_sub_right,real_inner_smul_left,
    zero_sub,inner_neg_right,norm_neg,norm_sub_sq_real,real_inner_comm y (D j).y]
  constructor <;> intro <;> linarith

lemma make_go (hl : 0≤l) (ha : l<a) (D : ι → Site E) (i : ι) (x : E) :
    Go a l D i x ↔
    ((D i).radius a=0 ∧ x=(D i).y ∧ ∀ j, (D j).test (-l) x ≤ 0) ∨
    (0<(D i).radius a ∧ ∃ G, (make a l hl ha D i x).Route G 0) := by
  rcases (Site.radius_nn (D i) a).eq_or_lt with e|e
  · simp only [go_zero e.symm, e.symm,true_and,lt_self_iff_false,false_and,or_false]
  have he : (make a l hl ha D i x).T=(D i).radius a := ite_eq_left e
  simp only [e.ne',false_and,false_or,e,true_and,Arena.Route,Arena.Clear,he,make_wall,Go]
  rfl

end PL01.Family.RealSigns.Charts
