import Family.IPCap
/-! One scalar test per directed pair and its realizing path. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Interp

namespace PairTest
open intervalIntegral

variable {g w : E} {b R q : ℝ} {v : ℝ → ℝ} {U : ℝ → E}

structure Turn (v : ℝ → ℝ) (b q : ℝ) : Prop where
  cell : q ∈ Icc (0:ℝ) 1
  left : q=0 ∨ b*q ≤ v q
  right : q=1 ∨ v q ≤ b*q

theorem turn_exists (b : ℝ) (h : Continuous v) : ∃ q, Turn v b q := by
  rcases le_or_gt (v 0) (b*0) with h0|h0
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,Or.inl rfl,Or.inr h0⟩
  rcases le_or_gt (b*1) (v 1) with h1|h1
  · exact ⟨1,right_mem_Icc.mpr zero_le_one,Or.inr h1,Or.inl rfl⟩
  let u (s : ℝ) := v s-b*s
  have hu : Continuous u := by unfold u;fun_prop
  obtain ⟨q,hq,hz⟩ := intermediate_value_Icc' zero_le_one hu.continuousOn
    (show 0 ∈ Icc (u 1) (u 0) from ⟨sub_nonpos.mpr h1.le,sub_nonneg.mpr h0.le⟩)
  exact ⟨q,hq,Or.inr (sub_eq_zero.mp hz).ge,Or.inr (sub_eq_zero.mp hz).le⟩

lemma Turn.le {r : ℝ} (h1 : Turn v b q) (h2 : Turn v b r) (hb : 0 < b)
    (hh : AntitoneOn v (Icc 0 1)) : q ≤ r := by
  by_contra! h
  have hl := h1.left.resolve_left (ne_of_gt (h2.cell.1.trans_lt h))
  have hr := h2.right.resolve_left (ne_of_lt (h.trans_le h1.cell.2))
  exact (not_le.mpr (mul_lt_mul_of_pos_left h hb)) (hl.trans ((hh h2.cell h1.cell h.le).trans hr))

def budget (v : ℝ → ℝ) (b R s : ℝ) :=
  s^2*(b*R/2)+R * ∫ r in s..1, v r

lemma Turn.min (h : Turn v b q) (hb : 0 < b) (hr : 0 ≤ R)
    (hh : AntitoneOn v (Icc 0 1)) (hc : Continuous v)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : budget v b R q ≤ budget v b R s := by
  let f (r : ℝ) := b*r
  have hf : Continuous f := by unfold f;fun_prop
  have hq := h.cell
  unfold budget
  rcases lt_trichotomy s q with lt|eq|gt
  · have hl := h.left.resolve_left (ne_of_gt (hs.1.trans_lt lt))
    have hh' := integral_mono_on (μ:=MeasureTheory.volume) lt.le
      (hf.intervalIntegrable s q) (hc.intervalIntegrable s q) (fun r h =>
        (mul_le_mul_of_nonneg_left h.2 hb.le).trans (hl.trans
          (hh ⟨hs.1.trans h.1,h.2.trans hq.2⟩ hq h.2)))
    unfold f at hh'
    rw [integral_const_mul,integral_id] at hh'
    rw [←integral_add_adjacent_intervals (hc.intervalIntegrable s q) (hc.intervalIntegrable q 1)]
    linarith only [mul_le_mul_of_nonneg_left hh' hr]
  · rw [eq]
  · have hl := h.right.resolve_left (ne_of_lt (gt.trans_le hs.2))
    have hh' := integral_mono_on (μ:=MeasureTheory.volume) gt.le
      (hc.intervalIntegrable q s) (hf.intervalIntegrable q s) (fun r h =>
        (hh hq ⟨hq.1.trans h.1,h.2.trans hs.2⟩ h.1).trans
          (hl.trans (mul_le_mul_of_nonneg_left h.1 hb.le)))
    unfold f at hh'
    rw [integral_const_mul,integral_id] at hh'
    rw [←integral_add_adjacent_intervals (hc.intervalIntegrable q s) (hc.intervalIntegrable s 1)]
    linarith only [mul_le_mul_of_nonneg_left hh' hr]

def disp (R : ℝ) (U : ℝ → E) (t : ℝ) : E := R • ∫ r in t..1, U r

lemma disp_dot (hc : Continuous U) (R : ℝ) (w : E) (t : ℝ) :
    ⟪w,disp R U t⟫ = R * ∫ r in t..1, ⟪w,U r⟫ := by
  rw [disp,real_inner_smul_right]
  exact congrArg (R*·) ((innerSL ℝ w).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ:=MeasureTheory.volume) t 1)).symm

omit [CompleteSpace E] in
lemma disp_short (h : Arc g w b v U) (hr : 0 ≤ R) {t s : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) :
    ‖disp R U t-disp R U s‖ ≤ |t-s| * R := by
  have h1 : ‖∫ r in t..s, U r‖ ≤ 1*|s-t| :=
    norm_integral_le_of_norm_le_const (fun _ h' => h.norm _ (uIcc_subset_Icc ht hs
      (uIoc_subset_uIcc h')))
  have hh := integral_add_adjacent_intervals (μ:=MeasureTheory.volume)
    (h.cont.intervalIntegrable t s) (h.cont.intervalIntegrable s 1)
  rw [disp,disp,←smul_sub,←hh,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,
    abs_sub_comm,mul_comm _ R]
  apply mul_le_mul_of_nonneg_left _ hr
  simpa using h1

lemma disp_own (h : Arc g w b v U) (hr : 0 ≤ R) {t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) : b*R/2*(1-t^2) ≤ ⟪g,disp R U t⟫ := by
  have hc : Continuous (fun r => ⟪g,U r⟫) := continuous_const.inner h.cont
  have hh := integral_mono_on (μ:=MeasureTheory.volume) ht.2
    ((show Continuous (fun r : ℝ => b*r) by fun_prop).intervalIntegrable t 1)
    (hc.intervalIntegrable t 1) (fun r h' => h.stay r ⟨ht.1.trans h'.1,h'.2⟩)
  rw [integral_const_mul,integral_id] at hh
  rw [disp_dot h.cont]
  linarith only [mul_le_mul_of_nonneg_left hh hr]

lemma disp_second (h : Arc g w b v U) (R t : ℝ) :
    ⟪w,disp R U t⟫ = R * ∫ r in t..1, v r := by
  simp_rw [disp_dot h.cont,h.eval]
