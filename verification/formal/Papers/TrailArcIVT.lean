import Papers.TrailArcContact
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Trails
open Interp
variable {a δ d e H l m r t : ℝ} {A U V X Y B C v z : E}

namespace Arc
open Seeds

lemma clip_sign {x i b : ℝ} (hb : 0<b) (he : i=max 0 (min 1 (x/b))) :
    (i < 1 → x ≤ i*b) ∧ (0 < i → i*b ≤ x) := by
  constructor
  · intro hi
    by_cases h : 1 ≤ x/b
    · have h' := le_max_right (0:ℝ) (min 1 (x/b))
      rw [←he,min_eq_left h] at h'
      exact (hi.not_ge h').elim
    exact (div_le_iff₀ hb).mp (by rw [he,min_eq_right (le_of_not_ge h)];exact le_max_right _ _)
  · intro hi
    have h : 0 < min 1 (x/b) := by
      by_contra! hv
      rw [max_eq_left hv] at he
      exact hi.ne' he
    apply (le_div_iff₀ hb).mp
    rw [he,max_eq_right h.le]
    exact min_le_right _ _

lemma interval_critical {R : ℝ} {F : ℝ → ℝ} (hp : 0 ≤ R)
    (h : ContinuousOn F (Icc 0 R)) :
    ∃ r ∈ Icc (0:ℝ) R, (r < R → 0 ≤ F r) ∧ ∀ s ∈ Icc (0:ℝ) R, 0 ≤ (s-r)*F r := by
  by_cases hl : 0 ≤ F 0
  · exact ⟨0,left_mem_Icc.mpr hp,fun _ => hl,fun _ hs => mul_nonneg (sub_nonneg.mpr hs.1) hl⟩
  by_cases hr : F R ≤ 0
  · exact ⟨R,right_mem_Icc.mpr hp,fun hu => (lt_irrefl _ hu).elim,
      fun _ hs => mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs.2) hr⟩
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hp h
    (show (0:ℝ) ∈ Icc (F 0) (F R) from ⟨le_of_not_ge hl,le_of_not_ge hr⟩)
  exact ⟨r,hr,fun _ => he.ge,fun _ _ => by rw [he,mul_zero]⟩

end Arc

end Coin.Trails
end PL01.Family
