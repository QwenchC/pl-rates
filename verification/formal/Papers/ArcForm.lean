import Papers.InnerDial
import Family.IPClosed
/-! Definite formulas for unit-speed pieces in physical time. -/
open Real Set Filter Metric
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Interp.Billiard
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type v} [Fintype ι]
variable {a l T b r s t u v q p δ : ℝ} {x y z : E} {X : ℝ → E} {L M : ℝ → ℝ}
variable {P : Arena E ι}
open MeasureTheory
open Anchor (bar)
variable {d : ℝ}

def velocity (a l d : ℝ) (x y : E) (t : ℝ) := two (spin a l d t) x y
def stroke (a l d : ℝ) (x y : E) (t : ℝ) :=
  if l=0 then (√d/a) • (PairTest.primitive 1 0 (a*t/√d) • x+
    PairTest.primitive 0 1 (a*t/√d) • y)
  else l⁻¹ • (bar a l d t • one (spin a l d t) x y+(a*t) • velocity a l d x y t)

lemma stroke_cont (a l d : ℝ) (x y : E) : Continuous (stroke a l d x y) := by
  by_cases h : l=0
  · unfold stroke; simp only [ite_eq_left h]
    unfold PairTest.primitive PairTest.ordinate;fun_prop
  unfold stroke; simp only [ite_eq_right h]
  unfold velocity one two spin Anchor.gain Anchor.theta bar
  fun_prop

lemma velocity_unit (h : Ortho x y) (a l d t : ℝ) : ‖velocity a l d x y t‖=1 :=
  (h.spin_pair _).2.1

lemma flat_velocity (ha : 0 < a) (x y : E) (t d : ℝ)
    (ht : a*t/√d ∈ Icc (0:ℝ) 1) :
    velocity a 0 d x y t=(a*t/√d) • x+√(1-(a*t/√d)^2) • y := by
  have he : Anchor.gain a 0=1 := by simp [Anchor.gain,ha.ne']
  simp only [velocity,two,spin,Anchor.theta,he,one_mul,mul_one,cos_arcsin,
    sin_arcsin (by linarith [ht.1] : -1 ≤ a*t/√d) ht.2]

lemma d_affine (h : Interior a 0 d t) (x y : E) :
    HasDerivAt (stroke a 0 d x y) (velocity a 0 d x y t) t := by
  have ha := h.ap
  have hi := h.ratio.1
  have he : Anchor.gain a 0=1 := by simp [Anchor.gain,ha.ne']
  rw [he,mul_one] at hi
  have hd := sqrt_pos.mpr h.pos
  have hx := ((hasDerivAt_id' t).const_mul a).div_const (√d)
  have h1 := ((PairTest.prim_deriv 1 0 hi.1 hi.2).comp t hx).smul_const x
  have h2 := ((PairTest.prim_deriv 0 1 hi.1 hi.2).comp t hx).smul_const y
  rw [flat_velocity ha x y _ _ (Ioo_subset_Icc_self hi)]
  unfold stroke; simp only
  convert! (h1.add h2).const_smul (√d/a) using 1
  simp only [PairTest.curve,zero_mul,one_mul,add_zero,zero_add,PairTest.ordinate]
  match_scalars <;> field_simp

lemma rotation (p : ℝ) (x y : E) :
    HasDerivAt (fun t => one t x y) (-two p x y) p ∧
    HasDerivAt (fun t => two t x y) (one p x y) p := by
  constructor
  · convert! ((hasDerivAt_cos p).smul_const x).sub ((hasDerivAt_sin p).smul_const y) using 1
    unfold two;module
  convert! ((hasDerivAt_sin p).smul_const x).add ((hasDerivAt_cos p).smul_const y) using 1
  unfold one;module

lemma d_stroke (h : Interior a l d t) (x y : E) :
    HasDerivAt (stroke a l d x y) (velocity a l d x y t) t := by
  rcases h.hl.eq_or_lt with he|hl
  · subst l;exact d_affine h x y
  have h₁ := ((rotation _ x y).1.scomp t h.dspin)
  have h₂ := ((rotation _ x y).2.scomp t h.dspin)
  have hb := h.bp
  have hu := (h.dbar.smul h₁).add (((hasDerivAt_id' t).const_mul a).smul h₂)
  unfold stroke; simp only [ite_eq_right hl.ne']
  convert! hu.const_smul l⁻¹ using 1
  simp only [Function.comp_apply,velocity]
  match_scalars <;> field_simp <;> ring

end PL01.Family.Interp.Billiard
