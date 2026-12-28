import Papers.Amplitude
/-! Paper I. Global supporting lines, with no differentiability assumed at the junctions. -/
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Bend
variable {p ℓ z t x y r s : ℝ}

variable {κ : Param} {h f : ℝ}

lemma line_one (H : Valid p ℓ) (y : ℝ) : 1-y ≤ amplitude p ℓ y :=
  (le_abs_self _).trans ((le_max_right _ _).trans (lower H y))

lemma line_p (H : Valid p ℓ) (y : ℝ) : 1-p*y ≤ amplitude p ℓ y :=
  (le_abs_self _).trans ((le_max_left _ _).trans (lower H y))

lemma line_right (H : Valid p ℓ) (y : ℝ) : y-1 ≤ amplitude p ℓ y := by
  rw [← neg_sub]
  exact (neg_le_abs _).trans ((le_max_right _ _).trans (lower H y))

lemma interior_line (H : Interior p ℓ) (hh : h ∈ Ioo 1 (1+boundary (param H))) :
    ∃ s, ∀ y, amplitude p ℓ h + s*(y-h) ≤ amplitude p ℓ y := by
  let κ := param H
  have h0 : 0 < h-1 := sub_pos.mpr hh.1
  have h1 : h-1 < boundary κ := by change h-1 < boundary (param H);linarith only [hh.2]
  obtain ⟨s,S⟩ := mark κ ⟨h0.le,h1.le⟩
  rw [add_sub_cancel,← on_middle H (Ioo_subset_Icc_self hh)] at S
  have hb : -p ≤ s ∧ s ≤ 1 := by simpa only [κ,param_p] using S.bounds
  refine ⟨s,fun y => ?_⟩
  rcases le_or_gt y 1 with a|a
  · have l := Mark.low (κ := κ) (left_mem_Icc.mpr (root_pos κ le_rfl).le)
    rw [lowD_start,lowR_start] at l
    have he : 1/(1+κ.a) = 1-p := by
      have ht : κ.a/(1+κ.a) = p := param_p H
      rw [← ht]
      have := κ.ha
      field_simp
      ring
    rw [he] at l
    linarith only [(l.chord S h0).right,mul_le_mul_of_nonpos_right hb.1 (sub_nonpos.mpr a),
      line_p H.valid y]
  rcases le_or_gt (1+boundary κ) y with b|b
  · linarith only [(S.chord .last h1).left,
      mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.mpr b),line_right H.valid y]
  rcases eq_or_ne h y with rfl|e
  · simp
  obtain ⟨_,T⟩ := mark κ (x := y-1) ⟨by linarith only [a],by linarith only [b]⟩
  rw [add_sub_cancel,← on_middle H ⟨a.le,b.le⟩] at T
  linarith only [S.strict_support T (by simpa using e)]

theorem supporting (H : Valid p ℓ) (h : ℝ) :
    ∃ s, ∀ y, amplitude p ℓ h + s*(y-h) ≤ amplitude p ℓ y := by
  by_cases hm : ∃ hi : Interior p ℓ, h ∈ Ioo 1 (1+boundary (param hi))
  · obtain ⟨hi,hh⟩ := hm
    exact interior_line hi hh
  have he := exact_base H h (fun hi => by
    by_contra! he
    exact hm ⟨hi,he⟩)
  rw [base H] at he
  split_ifs at he with hh
  · exact ⟨-1,fun y => by linarith only [he,line_one H y]⟩
  rcases le_total (1-p*h) (h-1) with ha|ha
  · rw [max_eq_right ha] at he
    exact ⟨1,fun y => by linarith only [he,line_right H y]⟩
  rw [max_eq_left ha] at he
  exact ⟨-p,fun y => by linarith only [he,line_p H y]⟩

theorem global_convex (H : Valid p ℓ) : ConvexOn ℝ univ (amplitude p ℓ) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let z := a*x+b*y
  obtain ⟨s,h⟩ := supporting H z
  change amplitude p ℓ z ≤ a * amplitude p ℓ x + b * amplitude p ℓ y
  have he : z = a*x+b*y := rfl
  linear_combination mul_le_mul_of_nonneg_left (h x) ha +
    mul_le_mul_of_nonneg_left (h y) hb + (z*s-amplitude p ℓ z)*hab+s*he

end PL01.Family.Bend
