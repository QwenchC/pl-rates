import Family.OHide
/-! The scalar recurrence for the concealed part of each arc. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Oracle

open intervalIntegral
variable {ε b r q s t T : ℝ}

def proj (ε x : ℝ) := x+2*ε^2*(1-x)
def bend (ε x : ℝ) := √(1-proj ε x ^ 2)
def arcLen (ε x : ℝ) := ∫ t in x..1, bend ε t

structure Regime (ε b : ℝ) : Prop where
  pos : 0 < ε
  cap : 2*ε^2 < 1
  start : 0 < b
  end_le : b ≤ 1

structure Rate (ε b r : ℝ) : Prop extends Regime ε b where
  gt : 0 < r
  lt : r < 1
  eq : r = ε*b*arcLen ε r

lemma proj_cont (ε : ℝ) : Continuous (proj ε) := by unfold proj;fun_prop
lemma bend_cont (ε : ℝ) : Continuous (bend ε) := by unfold bend proj;fun_prop

lemma arc_nonneg (h : t ≤ 1) : 0 ≤ arcLen ε t :=
  integral_nonneg h (fun _ _ => sqrt_nonneg _)

lemma arc_mono (ε : ℝ) (h : s ≤ t) : arcLen ε t ≤ arcLen ε s := by
  unfold arcLen
  rw [←integral_add_adjacent_intervals ((bend_cont ε).intervalIntegrable s t)
    ((bend_cont ε).intervalIntegrable t 1)]
  exact le_add_of_nonneg_left (integral_nonneg h (fun _ _ => sqrt_nonneg _))

lemma proj_ge (ε : ℝ) (h : t ≤ 1) : t ≤ proj ε t :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr h))

lemma proj_one (ε : ℝ) : proj ε 1 = 1 := by simp [proj]

lemma proj_lt (hc : 2*ε^2 < 1) (h : t < 1) : proj ε t < 1 := by
  unfold proj
  nlinarith only [mul_pos (sub_pos.mpr hc) (sub_pos.mpr h)]

lemma unit (hc : 2*ε^2 < 1) (h : t ∈ Icc (0:ℝ) 1) :
    (proj ε t)^2+(bend ε t)^2=1 := by
  have hl : proj ε t ≤ 1 := h.2.eq_or_lt.elim
    (fun e => by rw [e,proj_one]) (fun e => (proj_lt hc e).le)
  have hh : 0 ≤ 1-proj ε t^2 := by nlinarith [h.1.trans (proj_ge ε h.2)]
  rw [bend,sq_sqrt hh]
  ring

lemma arc_pos (hc : 2*ε^2 < 1) : 0 < arcLen ε 0 := by
  have ha : 0 < 1-proj ε 0 ^ 2 := by
    nlinarith [proj_lt hc zero_lt_one,proj_ge ε zero_le_one]
  exact integral_pos (by norm_num)
    (bend_cont ε).continuousOn (fun _ _ => sqrt_nonneg _)
    ⟨0,by simp,sqrt_pos_of_pos ha⟩

theorem Regime.solution (H : Regime ε b) : ∃ r, Rate ε b r := by
  let f (x : ℝ) := ε*b*arcLen ε x-x
  have hc : Continuous (arcLen ε) := by
    unfold arcLen
    convert! (continuous_primitive (μ:=MeasureTheory.volume)
      (fun a b => (bend_cont ε).intervalIntegrable a b) 1).neg using 1
    funext x
    exact integral_symm _ _
  have hf : Continuous f := by unfold f;fun_prop
  have hl : 0 < f 0 := by rw [show f 0=ε*b*arcLen ε 0-0 from rfl,sub_zero]
                          exact mul_pos (mul_pos H.pos H.start) (arc_pos H.cap)
  have hh : f 1 < 0 := by simp [f,arcLen]
  obtain ⟨r,h1,h2⟩ := intermediate_value_Icc' zero_le_one hf.continuousOn
    (show 0 ∈ Icc (f 1) (f 0) from ⟨hh.le,hl.le⟩)
  refine ⟨r,H,h1.1.lt_of_ne ?_,h1.2.lt_of_ne ?_,(sub_eq_zero.mp h2).symm⟩
  · rintro rfl;exact hl.ne h2.symm
  rintro rfl;exact hh.ne h2

lemma Rate.le (h : Rate ε b r) (k : Rate ε b q) : r ≤ q := by
  by_contra! hn
  exact hn.not_ge (h.eq.le.trans ((mul_le_mul_of_nonneg_left (arc_mono ε hn.le)
    (mul_pos h.pos h.start).le).trans k.eq.ge))

theorem Regime.unique (H : Regime ε b) : ∃! r, Rate ε b r := by
  obtain ⟨r,h⟩ := H.solution
  exact ⟨r,h,fun _ k => le_antisymm (k.le h) (h.le k)⟩

lemma longitudinal (ε t : ℝ) : (∫ x in t..1, proj ε x) =
    (1-t^2)/2+ε^2*(1-t)^2 := by
  unfold proj
  rw [integral_add (continuous_id'.intervalIntegrable _ _)
    ((show Continuous (fun x : ℝ => 2*ε^2*(1-x)) by fun_prop).intervalIntegrable _ _),
    integral_const_mul,integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id'.intervalIntegrable _ _),integral_const,integral_id,smul_eq_mul]
  ring

lemma project_exact (ε : ℝ) (hT : 0 < T) (t : ℝ) :
    T*(ε*T*(∫ x in t/T..1, proj ε x)) =
      ht ε T-ht ε t+ε*(ε*(T-t))^2 := by
  rw [longitudinal]
  unfold ht
  field_simp

lemma fund (he : 0 < ε) (hT : 0 < T) {G d u : ℝ} (hc : T ≤ G) (htl : t ≤ T)
    (hd : 0 ≤ d) (hm : d^2+u^2 ≤ (ε*(T-t))^2)
    (hd' : ε*T*(∫ x in t/T..1, proj ε x) ≤ d) (ht' : 0 ≤ t) :
    ht ε T-ht ε t+ε*(d^2+u^2)+margin G T*(d+u) ≤ G*d := by
  have h1 := mul_le_mul_of_nonneg_left hd' hT.le
  rw [project_exact _ hT] at h1
  have hb : ε*(T-t)/2 ≤ d := by
    apply le_of_mul_le_mul_left _ hT
    unfold ht at h1
    linarith only [h1,mul_nonneg he.le (sq_nonneg (ε*(T-t))),
      mul_nonneg (mul_nonneg he.le ht') (sub_nonneg.mpr htl)]
  have hu' : u ≤ ε*(T-t) := by
    have hx := mul_nonneg he.le (sub_nonneg.mpr htl)
    nlinarith only [hm,sq_nonneg d,hx]
  unfold margin
  linarith only [h1,mul_le_mul_of_nonneg_left hm he.le,
    mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 3*d-u by linarith only [hd,hu',hb])]

lemma long_le (hc : 2*ε^2 < 1) (hT : 0 < T) (he : 0 < ε) :
    ε*T*(∫ x in t/T..1, proj ε x) ≤ ε*(T-t) := by
  apply le_of_mul_le_mul_left _ hT
  rw [project_exact _ hT]
  unfold ht
  linarith only [mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr hc.le)) (sq_nonneg (T-t))]
