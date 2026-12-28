import Papers.LensEnd
/-! The initial tangent segment and the support test at its foot. -/
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
namespace Interp.Anchor
open PG (R2 dot norm2)
variable {a l T d r t s b c p k : ℝ}

def tangent (a l d s t : ℝ) : R2 :=
  polar (phase a l d s) (bar a l d s) ((a-l)*s+l*t)

def ride (a l d s t : ℝ) : R2 :=
  if t ≤ s then tangent a l d s t else wall a l d t

lemma joint (a l d s : ℝ) : tangent a l d s s=wall a l d s := by
  simp only [tangent,wall,show (a-l)*s+l*s=a*s by ring]

lemma past (a l d : ℝ) (hst : s ≤ t) : ride a l d s t=wall a l d t := by
  rcases hst.eq_or_lt with rfl|h
  · simp [ride,joint]
  simp [ride,h.not_ge]

lemma tangent_len (a d s t r : ℝ) (hl : 0 < l) :
    ‖tangent a l d s t-tangent a l d s r‖=l*|t-r| := by
  unfold tangent polar
  rw [add_sub_add_left_eq_sub,← sub_smul,add_sub_add_left_eq_sub,← mul_sub,norm_smul,
    ns,mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos hl]

namespace Lens
variable (H : Lens a l d T)
include H

lemma slack (hs : s ∈ Icc (0:ℝ) T) (t : ℝ) :
    ‖tangent a l d s t‖^2=d+l*a*t^2-l*(a-l)*(t-s)^2 := by
  rw [tangent,mag,H.bs hs];ring

lemma run (hs : s ∈ Icc (0:ℝ) T) :
    Rides a l d T (tangent a l d s 0) (wall a l d T) (ride a l d s) := by
  have ord : ∀ t ∈ Icc (0:ℝ) T, ∀ u ∈ Icc (0:ℝ) T, t ≤ u →
      ‖ride a l d s t-ride a l d s u‖ ≤ l*|t-u| := by
    intro t ht u hu htu
    by_cases h : u ≤ s
    · simp only [ride,ite_eq_left h,ite_eq_left (htu.trans h)]
      exact (tangent_len a d s t u H.hl).le
    by_cases hh : s ≤ t
    · rw [past a l d hh,past a l d (hh.trans htu)]
      exact H.arc_short ht hu
    have hus := le_of_not_ge h
    have hts := le_of_not_ge hh
    rw [past a l d hus,ride,ite_eq_left hts]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (wall a l d s) _).trans
    have h1 := tangent_len a d s t s H.hl
    rw [joint,abs_of_nonpos (sub_nonpos.mpr hts)] at h1
    have h2 := H.arc_short hs hu
    rw [abs_of_nonpos (sub_nonpos.mpr hus)] at h2
    rw [abs_of_nonpos (sub_nonpos.mpr htu)]
    linarith
  refine ⟨by simp [ride,hs.1],past _ _ _ hs.2,?_,?_⟩
  · intro t ht u hu
    rcases le_total t u with h|h
    · exact ord t ht u hu h
    rw [norm_sub_rev,abs_sub_comm];exact ord u hu t ht h
  intro t ht
  unfold ride
  split
  · rw [H.slack hs]
    exact sub_le_self _ (mul_nonneg (mul_pos H.hl H.diff).le (sq_nonneg _))
  exact (H.on_wall ht).le

lemma front {w : R2} (h : Fits a l d T w (wall a l d T)) (hs : s ∈ Ico (0:ℝ) T) :
    (a-l)*s ≤ ⟪aim a l d s,w⟫ := by
  obtain ⟨X,h⟩ := h
  have ht := H.terminal h hs
  rw [inner_sub_right,wall,aim,proj] at ht
  have hu := h.short s (Ico_subset_Icc_self hs) 0 (left_mem_Icc.mpr H.ht.le)
  rw [h.left,sub_zero,abs_of_nonneg hs.1] at hu
  have hi := (real_inner_le_norm (aim a l d s) (X s-w)).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  rw [aim,ns,inner_sub_right] at hi
  unfold aim;linarith

end Lens

end Interp.Anchor
end PL01.Family
