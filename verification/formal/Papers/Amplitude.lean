import Papers.Middle
import Family.WAbsolute
/-! Paper I. Amplitude on the entire real line, including negative steps. -/
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Bend
variable {p ℓ z t x y r s : ℝ}

variable {κ : Param} {h g f : ℝ}

def amplitude (p ℓ h : ℝ) := √(rate p ℓ h)

lemma base (H : Valid p ℓ) (h : ℝ) : max |1-p*h| |1-h| =
    if h ≤ 0 then 1-h else max (1-p*h) (h-1) := by
  rw [abs_eq_max_neg,abs_eq_max_neg]
  split_ifs with hn
  · have ht := mul_le_mul_of_nonpos_right H.hp' hn
    have hs := mul_nonpos_of_nonneg_of_nonpos H.hp.le hn
    exact le_antisymm (by apply max_le <;> apply max_le <;> linarith)
      (le_max_of_le_right (le_max_left _ _))
  · have ht := mul_le_mul_of_nonneg_right H.hp' (le_of_not_ge hn)
    have ht' : -(1-p*h) ≤ h-1 := by linarith
    have ht'' : 1-h ≤ 1-p*h := by linarith
    rw [show -(1-h) = h-1 by ring]
    exact le_antisymm (max_le (max_le (le_max_left _ _) (le_max_of_le_right ht'))
      (max_le (le_max_of_le_left ht'') (le_max_right _ _)))
      (max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))

lemma base_sq (H : Valid p ℓ) (h : ℝ) : max |1-p*h| |1-h| ^ 2 ≤ rate p ℓ h := by
  rw [base H]
  split_ifs with hh
  · rw [rate,ite_eq_left hh]
  by_cases hi : Interior p ℓ
  · by_cases a : 1 < h ∧ h < 1+boundary (param hi)
    · exact (strict_gap hi a.1 a.2).le
    have he : h ≤ 1 ∨ 1+boundary (param hi) ≤ h := by grind
    exact (gap_other hi (lt_of_not_ge hh) he).le
  rw [rate,ite_eq_right hh,dite_eq_right hi,scRate]

lemma lower (H : Valid p ℓ) (h : ℝ) : max |1-p*h| |1-h| ≤ amplitude p ℓ h :=
  Real.le_sqrt_of_sq_le (base_sq H h)

lemma exact_base (H : Valid p ℓ) (h : ℝ)
    (hh : ∀ hi : Interior p ℓ, h ≤ 1 ∨ 1+boundary (param hi) ≤ h) :
    amplitude p ℓ h = max |1-p*h| |1-h| := by
  have he : rate p ℓ h = max |1-p*h| |1-h| ^ 2 := by
    rw [base H]
    split_ifs with hn
    · rw [rate,ite_eq_left hn]
    by_cases hi : Interior p ℓ
    · exact (gap_other hi (lt_of_not_ge hn) (hh hi)).symm
    rw [rate,ite_eq_right hn,dite_eq_right hi,scRate]
  rw [amplitude,he,Real.sqrt_sq (le_max_of_le_left (abs_nonneg _))]

theorem compare (H : Interior p ℓ) (h : ℝ) :
    max |1-p*h| |1-h| < amplitude p ℓ h ↔ 1<h ∧ h<1+boundary (param H) := by
  constructor
  · contrapose!
    intro hn
    exact (exact_base H.valid h (fun _ => or_iff_not_imp_left.mpr fun ha =>
      hn (lt_of_not_ge ha))).le
  intro hh
  unfold amplitude
  apply Real.lt_sqrt_of_sq_lt
  rw [base H.valid,ite_eq_right (zero_lt_one.trans hh.1).not_ge]
  exact strict_gap H hh.1 hh.2

lemma on_middle (H : Interior p ℓ) (hh : h ∈ Icc 1 (1+boundary (param H))) :
    amplitude p ℓ h = factor (param H) h := by
  rw [amplitude,rate_interior H (zero_lt_one.trans_le hh.1),Real.sqrt_sq]
  rcases hh.1.eq_or_lt with e|a
  · subst h
    rw [factor,ite_eq_left le_rfl,mul_one]
    change 0 ≤ 1-(param H).p
    rw [param_p]
    exact sub_nonneg.mpr H.hp'.le
  rcases hh.2.eq_or_lt with e|b
  · rw [factor_high _ (by linarith)]
    exact sub_nonneg.mpr a.le
  exact ((sub_pos.mpr a).le.trans (le_max_right _ _)).trans (middle_gap _ a b).le

theorem strict_arc (H : Interior p ℓ) :
    StrictConvexOn ℝ (Icc 1 (1+boundary (param H))) (amplitude p ℓ) := by
  have h := strict_middle (param H)
  refine ⟨h.1,?_⟩
  intro x hx y hy hxy a b ha hb hab
  rw [on_middle H (h.1 hx hy ha.le hb.le hab),on_middle H hx,on_middle H hy]
  exact h.2 hx hy hxy ha hb hab

lemma Mark.bounds (H : Mark κ x f s) : -κ.p ≤ s ∧ s ≤ 1 := by
  have h0 := Mark.low (κ := κ) (left_mem_Icc.mpr (root_pos κ le_rfl).le)
  have hb := Mark.last (κ := κ)
  rw [lowD_start,lin,angle_start,arctan_zero,cos_zero,mul_one] at h0
  change Mark κ 0 _ (-κ.p) at h0
  cases H with
  | @low u hu =>
    constructor
    · have ha := (lin_mono κ).monotoneOn (left_mem_Icc.mpr (root_pos κ le_rfl).le) hu hu.1
      rw [lin,angle_start,arctan_zero,cos_zero,mul_one] at ha
      exact ha
    · exact ((Mark.low hu).chord hb ((low_le_join κ hu).trans_lt (critical_lt κ le_rfl))).rise.le
  | high hu =>
    exact ⟨(h0.chord (.high hu) (critical_pos κ hu)).rise.le,
      (high_end κ hu).rise.le⟩
  | last => exact ⟨(h0.chord hb (boundary_pos κ)).rise.le,le_rfl⟩

theorem rate_strict (H : Valid p ℓ) : StrictConvexOn ℝ univ (rate p ℓ) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ hxy a b ha hb hab
  have ht := Relative.fixed_all H x y (le_refl (0:ℝ)) zero_le_one ha.le hb.le hab
  simp only [Relative.factorSq,ite_true,sub_zero,one_pow,mul_one] at ht
  have hw : 0 < p^2*(a*b)*(x-y)^2 :=
    mul_pos (mul_pos (pow_pos H.hp 2) (mul_pos ha hb)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
  exact lt_of_lt_of_le (lt_add_of_pos_right _ hw) ht

end PL01.Family.Bend
