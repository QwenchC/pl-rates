import Family.DScalar
/-! The support integral and the curve realizing it. -/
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

def density (t s : ℝ) := curve t (ordinate t) (max t s)

lemma area_one (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ s in (0:ℝ)..1, density t s) = extent 0 t := by
  have hh := closed_int t (ordinate t) t zero_lt_one le_rfl
    (left_mem_Icc.mpr (zero_le_one' ℝ))
  simp only [evalArc,split,div_one,min_eq_right ht.2,max_eq_right ht.1,one_mul,sub_zero,
    inv_one,curve,PairTest.primitive,Real.arcsin_one] at hh
  have hq : ordinate t ^ 2 = 1-t^2 := sq_sqrt (by nlinarith [ht.1,ht.2])
  unfold density curve
  rw [hh]
  simp only [extent,arccos,show ordinate 1=0 by norm_num [ordinate]]
  linarith only [hq,congrArg (fun x => t*x) hq]

lemma part (ht : t ∈ Icc (0:ℝ) 1) (hT : T ∈ Ioc (0:ℝ) 1) :
    T * (∫ s in (0:ℝ)..1, density t (T*s)) ≤ extent 0 t := by
  rw [integral_comp_mul_left (density t) hT.1.ne',smul_eq_mul,←mul_assoc,
    mul_inv_cancel₀ hT.1.ne',one_mul,mul_zero,mul_one,←area_one ht]
  have h : Continuous (density t) := by unfold density curve ordinate;fun_prop
  rw [←integral_add_adjacent_intervals (h.intervalIntegrable 0 T) (h.intervalIntegrable T 1)]
  apply le_add_of_nonneg_right
  apply integral_nonneg hT.2
  intro s _
  exact add_nonneg (mul_nonneg ht.1 (ht.1.trans (le_max_left _ _)))
    (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))

omit [CompleteSpace E] in
lemma profile_eq (hw : ‖w‖=1) (h : ⟪g,w⟫/‖g‖=t) (b s : ℝ) :
    profile g w b s = density t (b/‖g‖*s) := by
  simp only [profile,PairTest.rate,PairTest.height,hw,h,one_pow,div_one,density,curve,
    ordinate,div_mul_eq_mul_div]

structure Tail (g : E) (a r : ℝ) (D : ℝ → E) : Prop where
  last : D 1=0
  speed : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖D s-D t‖ ≤ |s-t| * r
  own : ∀ t ∈ Icc (0:ℝ) 1, a*r*r/2*(1-t^2) ≤ ⟪g,D t⟫

variable {D : ℝ → E}

omit [CompleteSpace E] in
theorem support (hD : Tail g a r D) (hw : ‖w‖=1) (hg : 0 < ‖g‖)
    (ha : 0 < a) (hr : 0 ≤ r) (hb : a*r ≤ ‖g‖)
    (h : ⟪g,w⟫/‖g‖=t) (ht : t ∈ Icc (0:ℝ) 1) :
    a*⟪w,D 0⟫ ≤ ‖g‖*extent 0 t := by
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  rcases hr.eq_or_lt with e|e
  · have he := hD.speed _ h0 _ (right_mem_Icc.mpr zero_le_one)
    simp only [hD.last,sub_zero,←e,mul_zero] at he
    rw [norm_eq_zero.mp (le_antisymm he (norm_nonneg _)),inner_zero_right,mul_zero]
    exact mul_nonneg hg.le (ht.1.trans (extent_ge zero_le_one t))
  have hpos := mul_pos ha e
  obtain ⟨U,hU⟩ := velocity hpos hb w
  have hh := extremal hU hpos hr hD.last hD.speed hD.own _ h0
  simp_rw [profile_eq hw h] at hh
  have hh' := part ht ⟨div_pos hpos hg,(div_le_one hg).mpr hb⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hg] at hh'
  linarith only [hh',mul_le_mul_of_nonneg_left hh ha.le]

theorem reaches (hg : ‖g‖=1) (hw : ‖w‖=1) (h : ⟪g,w⟫=t)
    (ht : t ∈ Icc (0:ℝ) 1) (ha : 0 < a) :
    ∃ D, Tail g a (1/a) D ∧ ⟪w,D 0⟫=extent 0 t/a := by
  obtain ⟨U,hU⟩ := velocity zero_lt_one hg.ge w
  have he : ⟪g,w⟫/‖g‖=t := by rw [hg,h,div_one]
  refine ⟨disp (1/a) U, ⟨by simp [disp], fun _ hs _ ht =>
    disp_short hU (by positivity) hs ht, fun s hs => ?_⟩, ?_⟩
  · rw [mul_one_div_cancel ha.ne']
    exact disp_own hU (by positivity) hs
  rw [disp_second hU]
  simp_rw [profile_eq hw he,hg,div_one,one_mul,area_one ht]
  ring
