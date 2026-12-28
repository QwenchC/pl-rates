import Papers.Chord
/-! Paper I. Strict convexity across the junction and at the closed ends. -/
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Bend
variable {p ℓ z t x y r s : ℝ}

variable {κ : Param} {a b f g : ℝ}

inductive Mark (κ : Param) : ℝ → ℝ → ℝ → Prop
  | low {v} (hv : v ∈ Icc 0 (root κ 0)) : Mark κ (lowD κ v) (lowR κ v) (lin κ v)
  | high {v} (hv : 0 ≤ v) : Mark κ (critical κ v) (rho κ v) (curved κ v)
  | last : Mark κ (boundary κ) (boundary κ) 1

lemma mark (κ : Param) (hx : x ∈ Icc 0 (boundary κ)) :
    ∃ s, Mark κ x (factor κ (1+x)) s := by
  rcases hx.1.eq_or_lt with e|h
  · subst x
    have H := Mark.low (κ := κ) (left_mem_Icc.mpr (root_pos κ le_rfl).le)
    rw [lowD_start,lowR_start,lin,angle_start,arctan_zero,cos_zero,mul_one] at H
    have he : factor κ (1+0) = 1/(1+κ.a) := by
      rw [add_zero,factor,ite_eq_left le_rfl]
      have := κ.ha
      field_simp
      ring
    rw [he]
    exact ⟨_,H⟩
  rcases hx.2.eq_or_lt with e|h'
  · subst x
    rw [factor_high κ (by linarith),add_sub_cancel_left]
    exact ⟨1,.last⟩
  rcases le_or_gt x (critical κ 0) with hl|hl
  · have H := lowSolve_spec κ h hl
    have A := Mark.low (κ := κ) (Ioc_subset_Icc_self H.1)
    rw [H.2] at A
    rw [factor_low κ h hl]
    exact ⟨_,A⟩
  · have H := critSolve_spec κ hl.le h'
    have A := Mark.high (κ := κ) H.1
    have B := factor_crit κ H.1
    rw [H.2] at A B
    rw [B]
    exact ⟨_,A⟩

lemma low_le_join (κ : Param) (ha : a ∈ Icc 0 (root κ 0)) :
    lowD κ a ≤ critical κ 0 := by
  rw [← lowD_end]
  exact (lowD_mono κ).monotoneOn ha (right_mem_Icc.mpr (root_pos κ le_rfl).le) ha.2

lemma low_cross (ha : a ∈ Icc 0 (root κ 0)) (hb : 0 ≤ b) (h : lowD κ a < critical κ b) :
    Chord (lowD κ a) (lowR κ a) (lin κ a) (critical κ b) (rho κ b) (curved κ b) := by
  rcases ha.2.eq_or_lt with e|h'
  · subst a
    rw [lowD_end] at h
    rw [lowD_end,lowR_end,joint]
    exact high_chord κ le_rfl (hb.lt_of_ne (by rintro rfl;exact h.false))
  have H := low_chord κ ha.1 le_rfl h'
  rw [lowD_end,lowR_end,joint] at H
  rcases hb.eq_or_lt with rfl|hb
  · exact H
  exact H.trans (high_chord κ le_rfl hb)

lemma Mark.chord (H : Mark κ x f r) (K : Mark κ y g s) (h : x < y) :
    Chord x f r y g s := by
  have h0 := critical_lt κ (le_refl (0:ℝ))
  cases H with
  | @low u hu =>
    cases K with
    | @low v hv =>
      exact low_chord κ hu.1 hv.2 ((lowD_mono κ).lt_iff_lt hu hv |>.mp h)
    | high hv => exact low_cross hu hv h
    | last =>
      rcases (low_le_join κ hu).eq_or_lt with e|l
      · have he := (lowD_mono κ).injOn hu (right_mem_Icc.mpr (root_pos κ le_rfl).le)
          (e.trans (lowD_end κ).symm)
        subst u
        rw [lowD_end,lowR_end,joint]
        exact high_end κ le_rfl
      exact (low_cross hu le_rfl l).trans (high_end κ le_rfl)
  | @high u hu =>
    cases K with
    | low hv =>
      exact False.elim (h.not_ge ((low_le_join κ hv).trans
        ((critical_mono κ).monotoneOn (le_refl (0:ℝ)) hu hu)))
    | high hv => exact high_chord κ hu ((critical_mono κ).lt_iff_lt hu hv |>.mp h)
    | last => exact high_end κ hu
  | last =>
    cases K with
    | low hv => exact False.elim (h.not_ge ((low_le_join κ hv).trans h0.le))
    | high hv => exact False.elim (h.not_ge (critical_lt κ hv).le)
    | last => exact False.elim (lt_irrefl _ h)

lemma Mark.strict_support (H : Mark κ x f r) (K : Mark κ y g s) (h : x ≠ y) :
    f + r*(y-x) < g := by
  rcases lt_or_gt_of_ne h with hl|hl
  · linarith only [(H.chord K hl).left]
  · linarith only [(K.chord H hl).right]

lemma strict_middle (κ : Param) :
    StrictConvexOn ℝ (Icc 1 (1+boundary κ)) (factor κ) := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy hxy a b ha hb hab
  let z := a*x+b*y
  have hz : z ∈ Icc 1 (1+boundary κ) := (convex_Icc _ _ (𝕜 := ℝ)) hx hy ha.le hb.le hab
  have hz1 : z ≠ x := by
    intro h
    have he : b*(x-y) = 0 := by unfold z at h;linear_combination x*hab - h
    exact hxy (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hb.ne'))
  have hz2 : z ≠ y := by
    intro h
    have he : a*(x-y) = 0 := by unfold z at h;linear_combination h - y*hab
    exact hxy (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ha.ne'))
  have mk (w : ℝ) (hw : w ∈ Icc 1 (1+boundary κ)) : ∃ s, Mark κ (w-1) (factor κ w) s := by
    simpa using mark κ (x := w-1) ⟨by linarith only [hw.1],by linarith only [hw.2]⟩
  obtain ⟨_,X⟩ := mk x hx
  obtain ⟨_,Y⟩ := mk y hy
  obtain ⟨r,Z⟩ := mk z hz
  have h1 := mul_lt_mul_of_pos_left (Z.strict_support X (by simpa using hz1)) ha
  have h2 := mul_lt_mul_of_pos_left (Z.strict_support Y (by simpa using hz2)) hb
  change factor κ z < a * factor κ x + b * factor κ y
  have he : z = a*x+b*y := rfl
  linear_combination h1+h2+(z*r-factor κ z)*hab+r*he

end PL01.Family.Bend
