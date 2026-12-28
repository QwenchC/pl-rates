import Family.IPQuarter
/-! The scalar radial envelope and its unique critical cosine. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Radial
open Interp Interp.PairTest intervalIntegral
variable {p t u r c T S a : ℝ} {g w x y z : E}

/-- Support in a direction making cosine t with the gradient. -/
def extent (p t : ℝ) := t+(1-p)*ordinate t*arccos t/2

def Critical (p t : ℝ) := 0 < t ∧ t < 1 ∧ t*extent p t=(1+p)/2

lemma extent_ge (hp : p ≤ 1) (t : ℝ) : t ≤ extent p t :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hp) (sqrt_nonneg _)) (arccos_nonneg t)) (by norm_num))

lemma extent_gt (hp : p < 1) (ht : t ∈ Ioo (0:ℝ) 1) : t < extent p t := by
  have hq : 0 < 1-t^2 := by nlinarith [ht.1,ht.2]
  exact lt_add_of_pos_right _ (div_pos (mul_pos
    (mul_pos (sub_pos.mpr hp) (sqrt_pos.mpr hq)) (arccos_pos.mpr ht.2)) (by norm_num))

lemma extent_one (p : ℝ) : extent p 1=1 := by simp [extent,ordinate]



lemma increasing (hp : 0 ≤ p) (hp' : p ≤ 1) : MonotoneOn (extent p) (Icc 0 1) := by
  have step (s : ℝ) (hs : s ∈ interior (Icc (0:ℝ) 1)) :
      HasDerivAt (extent p) (1-(1-p)*(1+arccos s*s/ordinate s)/2) s ∧
       0 ≤ 1-(1-p)*(1+arccos s*s/ordinate s)/2 := by
    rw [interior_Icc] at hs
    have h := hs.1
    have h' := hs.2
    have hq : 0 < 1-s^2 := by nlinarith
    have ho := sqrt_pos_of_pos hq
    constructor
    · have hc := Real.hasDerivAt_arccos (x:=s) (by linarith) h'.ne
      have hx : HasDerivAt (fun z : ℝ => z^2) (2*s) s := by
        convert! (hasDerivAt_id' s).pow 2 using 1; norm_num
      have hy : HasDerivAt ordinate (-(2*s)/(2*ordinate s)) s :=
        (hx.const_sub 1).sqrt hq.ne'
      convert! (hasDerivAt_id' s).add (((hy.const_mul (1-p)).mul hc).div_const 2) using 1
      unfold ordinate
      field_simp
      ring
    have htan := Real.lt_tan (arccos_pos.mpr h') (arccos_lt_pi_div_two.mpr h)
    rw [Real.tan_eq_sin_div_cos,Real.sin_arccos,Real.cos_arccos (by linarith) h'.le,
      lt_div_iff₀ h] at htan
    have hdiv : arccos s*s/ordinate s ≤ 1 := (div_le_one ho).mpr htan.le
    linarith only [mul_le_mul_of_nonneg_left hdiv (sub_nonneg.mpr hp'),hp]
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold extent ordinate;fun_prop)
    (fun s hs => (step s hs).1.differentiableAt.differentiableWithinAt)
  intro s hs
  rw [(step s hs).1.deriv]
  exact (step s hs).2

lemma ratio (hp : p ≤ 1) (hu : 0 ≤ u) (ht : u ≤ t) :
    extent p t * u ≤ extent p u * t := by
  have ho : ordinate t ≤ ordinate u := sqrt_le_sqrt (by nlinarith)
  have h := mul_le_mul (mul_le_mul ho (arccos_le_arccos ht) (arccos_nonneg t)
    (show 0 ≤ ordinate u from sqrt_nonneg _)) ht hu
    (mul_nonneg (sqrt_nonneg _) (arccos_nonneg _))
  unfold extent
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hp)]

theorem critical (hp : 0 ≤ p) (hp' : p < 1) : ∃! t, Critical p t := by
  obtain ⟨s,hs,he⟩ := intermediate_value_Ioo (f:=fun x => x*extent p x)
    (a:=0) (b:=1) zero_le_one (by unfold extent ordinate;fun_prop)
    (show (1+p)/2 ∈ Ioo _ _ from ⟨by linarith, by simp only [extent_one];linarith⟩)
  refine ⟨s,⟨hs.1,hs.2,he⟩,?_⟩
  rintro t ⟨h1,h2,h3⟩
  have inc := increasing hp hp'.le
  have sp := extent_ge hp'.le s
  have tp := extent_ge hp'.le t
  change s*extent p s=_ at he
  rcases lt_trichotomy t s with h|h|h
  · have hh := inc ⟨h1.le,h2.le⟩ (Ioo_subset_Icc_self hs) h.le
    nlinarith [hs.1]
  · exact h
  have hh := inc (Ioo_subset_Icc_self hs) ⟨h1.le,h2.le⟩ h.le
  nlinarith [hs.1]

/-- Two alternative ways of bounding a radius combine without loss. -/
lemma combine (hp : 0 ≤ p) (hp' : p < 1) (hc : Critical p c)
    (ht : 0 ≤ t) (hS : 0 ≤ S) (hr : r ≤ extent p t)
    (hleft : 1+p ≤ S^2 + 2*t*r) : r ≤ (extent p c/c)*(t+S) := by
  rw [div_mul_eq_mul_div,le_div_iff₀ hc.1]
  have hx := extent_ge hp'.le c
  rcases le_total c t with h|h
  · linarith only [mul_le_mul_of_nonneg_right hr hc.1.le,ratio hp'.le hc.1.le h,
      mul_nonneg (hc.1.le.trans hx) hS]
  have hm := hr.trans (increasing hp hp'.le ⟨ht,h.trans hc.2.1.le⟩
    ⟨hc.1.le,hc.2.1.le⟩ h)
  have hs : c ≤ t+S := by
    by_contra! e
    have hh := mul_le_mul_of_nonneg_left hm ht
    have hd := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 2*extent p c-(c-t) by linarith)
    nlinarith only [hh,hd,hleft,hc.2.2,sq_lt_sq' (by linarith : -(c-t)<S)
      (show S<c-t by linarith)]
  exact mul_le_mul hm hs hc.1.le (hc.1.le.trans hx)
