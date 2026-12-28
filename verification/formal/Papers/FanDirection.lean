import Papers.FanContact
/-! Paper IV. A directional comparison gives an active slope for every supporting
direction. This also applies at a horizontal minimum. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.PG.Fan
variable {ℓ p x y u v w b e A r s K : ℝ}

variable {k t : ℝ} {P Q : R2}

namespace Motion
variable (M : Motion ℓ p K k)

namespace FanLaw
variable {M : Motion ℓ p K k} {c : ℝ} (H : M.FanLaw c)
include H


lemma contact_direction (P d : R2) (m b : ℝ)
    (hh : ∀ t : ℝ,M.problem.F P+t*b+t^2*m ≤ M.problem.F (P+t • d)) :
    ∃ g ∈ M.slopes P, b ≤ ⟪d,g⟫ := by
  let B := size (p:=p) (k:=k) P+1
  let J := Icc (-(B/c)) (B/c)
  have h : ∀ᶠ s in 𝓝[>] (0:ℝ), ∃ t ∈ J,
      M.problem.F P+s*b ≤ M.line P t+s*⟪d,M.grad P t⟫+s^2*(quad (ℓ:=ℓ) d-m) := by
    have ht : Continuous (fun s : ℝ => size (p:=p) (k:=k) (P+s • d)) :=
      size_cont.comp (by fun_prop)
    have hB : size (p:=p) (k:=k) (P+(0:ℝ) • d)<B := by simp [B]
    filter_upwards [((ht.tendsto 0).eventually (gt_mem_nhds hB)).filter_mono
      nhdsWithin_le_nhds] with s hs
    obtain ⟨t,hu⟩ := (H.exists_arg (P+s • d)).1
    have he : M.pen (P+s • d) t=M.reg (P+s • d) := hu
    refine ⟨t,H.window (le_of_lt hs) ((H.nonneg _).trans he.ge),?_⟩
    have hl := hh s
    rw [← M.at_arg hu,M.perturb] at hl
    linarith only [hl]
  obtain ⟨t,_,ht,hg⟩ := select_active isCompact_Icc (M.line_cont H.cont P)
    (continuous_const.inner (𝕜:=ℝ) (M.slope_cont P)) (fun t _ => H.bounded P t) h
  have he : t ∈ M.arg P := by
    rw [line,add_sub_assoc,total] at ht
    exact add_left_cancel ht
  exact ⟨_,mem_image_of_mem _ he,hg⟩

lemma horizontal (P : R2) (hh : ∀ x,M.problem.F P ≤ M.problem.F (atY x (P 1))) :
    ∃ g ∈ M.slopes P, ∃ d ∈ M.slopes P, g 0 ≤ 0 ∧ 0 ≤ d 0 := by
  have hv (x : ℝ) : ∃ g ∈ M.slopes P,0 ≤ x*g 0 := by
    have ht (s : ℝ) :
        M.problem.F P+s*0+s^2*0 ≤ M.problem.F (P+s • atY x 0) := by
      have he : P+s • atY x 0=atY (P 0+s*x) (P 1) := by
        ext i;fin_cases i <;> simp [atY]
      simpa only [mul_zero,add_zero,he] using (show M.problem.F P ≤
        M.problem.F (P+s • atY x 0) by rw [he];exact hh _)
    obtain ⟨g,hg,hu⟩ := H.contact_direction P (atY x 0) 0 0 ht
    rw [dot] at hu
    exact ⟨g,hg,by simpa [atY] using hu⟩
  obtain ⟨g,hg,h1⟩ := hv (-1)
  obtain ⟨d,hd,h2⟩ := hv 1
  exact ⟨g,hg,d,hd,by linarith,by linarith⟩

lemma landscape : Landscape M.problem.F M.slopes ℓ p where
  low := M.curve.low
  hp := M.hp
  at0 := H.zero.le
  cont := H.continuous
  base P := (le_add_of_nonneg_right (H.nonneg P) : quad (ℓ:=ℓ) P ≤ _)
  compact P := (H.compact_arg P).image (M.slope_cont P)
  nonempty P := (H.exists_arg P).1.image _
  support P g hg Q := by
    obtain ⟨t,ht,rfl⟩ := hg
    rw [← M.at_arg ht,← M.expand]
    exact H.bounded _ _
  pair _ := H.pair
  horizontal := H.horizontal

end FanLaw

end Motion

end PL01.Family.PG.Fan
