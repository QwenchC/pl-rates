import Family.IPQuarter
/-! A one-coordinate convex correction with a capped second derivative. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

open intervalIntegral

variable {ε G x y z d : ℝ}

structure Level (ε G : ℝ) : Prop where
  pos : 0 < ε
  gt : 0 < G

def den (ε G t : ℝ) := max (2*ε^2*G) (G-t)
def curve (ε G t : ℝ) := ε*G/den ε G t
def slope (ε G x : ℝ) := ∫ t in (0:ℝ)..x, curve ε G t
def bump (ε G x : ℝ) := ∫ t in (0:ℝ)..x, slope ε G t
def gap (ε G x y : ℝ) := bump ε G y-bump ε G x-(y-x)*slope ε G x

lemma origin (ε G : ℝ) : bump ε G 0=0 ∧ slope ε G 0=0 := by simp [bump,slope]

namespace Level
variable (h : Level ε G)
include h

lemma den_pos (t : ℝ) : 0 < den ε G t := lt_of_lt_of_le
  (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos h.pos)) h.gt) (le_max_left _ _)

lemma bounds (t : ℝ) : 0 < curve ε G t ∧ curve ε G t ≤ 1/(2*ε) := by
  have he := h.pos
  refine ⟨div_pos (mul_pos he h.gt) (h.den_pos _),?_⟩
  rw [curve,div_le_div_iff₀ (h.den_pos _) (by positivity),one_mul]
  exact (show ε*G*(2*ε)=2*ε^2*G by ring).le.trans (le_max_left _ _)

lemma cont : Continuous (curve ε G) := by
  have hd : Continuous (den ε G) := by unfold den;fun_prop
  exact continuous_const.div hd (fun x => (h.den_pos x).ne')

lemma slope_deriv (x : ℝ) : HasDerivAt (slope ε G) (curve ε G x) x :=
  integral_hasDerivAt_right (h.cont.intervalIntegrable _ _)
    (h.cont.stronglyMeasurableAtFilter _ _) h.cont.continuousAt

lemma slope_cont : Continuous (slope ε G) := continuous_iff_continuousAt.mpr
  (fun x => (h.slope_deriv x).continuousAt)

lemma deriv (x : ℝ) : HasDerivAt (bump ε G) (slope ε G x) x :=
  integral_hasDerivAt_right (h.slope_cont.intervalIntegrable _ _)
    (h.slope_cont.stronglyMeasurableAtFilter _ _) h.slope_cont.continuousAt

lemma continuous : Continuous (bump ε G) := continuous_iff_continuousAt.mpr
  (fun x => (h.deriv x).continuousAt)

lemma lip (x y : ℝ) : |slope ε G x-slope ε G y| ≤ |x-y|/(2*ε) := by
  rw [slope,slope,integral_interval_sub_left (h.cont.intervalIntegrable (μ:=MeasureTheory.volume) 0 x)
    (h.cont.intervalIntegrable 0 y),← Real.norm_eq_abs]
  have hh := norm_integral_le_of_norm_le_const (a:=y) (b:=x) (f:=curve ε G)
    (C:=1/(2*ε)) (fun t _ => by rw [Real.norm_eq_abs,abs_of_pos (h.bounds t).1];exact (h.bounds t).2)
  rwa [div_mul_eq_mul_div,one_mul] at hh

lemma formula (x y : ℝ) : gap ε G x y=∫ t in x..y, (y-t)*curve ε G t := by
  have hh (t : ℝ) : HasDerivAt (fun u => bump ε G u+(y-u)*slope ε G u)
      ((y-t)*curve ε G t) t := by
    convert! (h.deriv t).add (((hasDerivAt_id' t).const_sub y).mul (h.slope_deriv t)) using 1
    ring
  have hc := h.cont
  rw [integral_eq_sub_of_hasDerivAt (f:=fun u => bump ε G u+(y-u)*slope ε G u)
    (fun t _ => hh t) ((show Continuous (fun t => (y-t)*curve ε G t) by fun_prop).intervalIntegrable _ _)]
  unfold gap
  ring

lemma nn (x y : ℝ) : 0 ≤ gap ε G x y := by
  rw [h.formula]
  rcases le_total x y with hl|hl
  · exact integral_nonneg hl (fun t ht => mul_nonneg (sub_nonneg.mpr ht.2) (h.bounds _).1.le)
  rw [integral_symm,←integral_neg]
  exact integral_nonneg hl
    (fun t ht => neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.1) (h.bounds _).1.le))

lemma top (x y : ℝ) : gap ε G x y ≤ (y-x)^2/(2*ε) := by
  have hh : gap ε G x y+gap ε G y x=(y-x)*(slope ε G y-slope ε G x) := by
    unfold gap;ring
  have hl := mul_le_mul_of_nonneg_left (h.lip y x) (abs_nonneg (y-x))
  rw [←abs_mul,←mul_div_assoc,←sq,sq_abs] at hl
  linarith only [hh,h.nn y x,(le_abs_self _).trans hl]

lemma low (hy : 0 ≤ y) (hy' : y ≤ G) : bump ε G y ≤ ε*y^2 := by
  have he := h.pos
  have hc := h.cont
  have hf : Continuous (fun t => (y-t)*curve ε G t) := by fun_prop
  have hh := integral_mono_on (μ:=MeasureTheory.volume) hy (hf.intervalIntegrable 0 y)
    ((show Continuous (fun _ : ℝ => ε*y) from continuous_const).intervalIntegrable 0 y)
    (fun t ht => by
      rw [curve,←mul_div_assoc,div_le_iff₀ (h.den_pos t)]
      have h1 : G-t ≤ den ε G t := le_max_right _ _
      linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg he.le hy),
        mul_nonneg (mul_nonneg he.le ht.1) (sub_nonneg.mpr hy')])
  rw [←h.formula,gap,(origin ε G).1,(origin ε G).2,integral_const,smul_eq_mul] at hh
  linarith only [hh]

lemma flat (hx : x ≤ G) (hk : G-x ≤ 2*ε^2*G) :
    gap ε G x G=(G-x)^2/(4*ε) := by
  have he := h.pos
  have hg := h.gt
  rw [h.formula]
  have eq : (∫ t in x..G, (G-t)*curve ε G t) =
      (∫ t in x..G, (G-t)/(2*ε)) := by
    apply integral_congr
    rw [uIcc_of_le hx]
    intro t ht
    simp only [curve,den,max_eq_left (show G-t≤2*ε^2*G by linarith only [ht.1,hk])]
    field_simp
  rw [eq,integral_div,integral_sub (continuous_const.intervalIntegrable _ _)
    (continuous_id'.intervalIntegrable _ _),integral_const,integral_id,smul_eq_mul]
  field_simp
  ring

lemma hides (hy : y ≤ G) (hd : 0 ≤ d) (hd' : d ≤ ε*G) :
    (G-y)*d-ε*d^2 ≤ gap ε G y G := by
  let x := G-2*ε*d
  have he := h.pos
  have hx : x ≤ G := sub_le_self _ (by positivity)
  have hk : G-x ≤ 2*ε^2*G := by unfold x;linarith only [mul_le_mul_of_nonneg_left hd' he.le]
  rcases le_total x y with hl|hl
  · rw [h.flat hy (by linarith only [hl,hk])]
    rw [le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (G-y-2*ε*d)]
  have hc := h.cont
  have hf : Continuous (fun t => (G-t)*curve ε G t) := by fun_prop
  have bound (t : ℝ) (ht : t ∈ Icc y x) : d ≤ (G-t)*curve ε G t := by
    have ht' : 2*ε*d ≤ G-t := by unfold x at ht;linarith only [ht.2]
    rw [curve,←mul_div_assoc,le_div_iff₀ (h.den_pos t),den]
    rcases le_total (G-t) (2*ε^2*G) with h1|h1
    · rw [max_eq_left h1]
      linarith only [mul_le_mul_of_nonneg_right ht' (mul_pos he h.gt).le]
    rw [max_eq_right h1,mul_comm d]
    exact mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr (ht.2.trans hx))
  have hh := integral_mono_on (μ:=MeasureTheory.volume) hl
    (continuous_const.intervalIntegrable y x) (hf.intervalIntegrable y x) bound
  rw [integral_const,smul_eq_mul] at hh
  rw [h.formula,←integral_add_adjacent_intervals (hf.intervalIntegrable y x)
    (hf.intervalIntegrable x G),←h.formula,h.flat hx hk]
  have eq : (G-x)^2/(4*ε)=ε*d^2 := by unfold x;field_simp;ring
  rw [eq]
  unfold x at hh
  linarith only [hh]
