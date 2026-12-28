import Papers.KelpSide
open Real Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
variable {a b c d e f h k l m n p q r s t u v w x y z A B C K R V α β γ δ ε ρ σ τ ξ : ℝ}
open Planar
variable {D Z G J P U : Space} {T T' Y : ℝ → Space}
variable {F₀ F₂ J₀ J₂ S Q W L o : ℝ}

def clipped (z b o w τ t β : ℝ) :=
  let q := min t τ
  let l := lengthT z q
  j₀ o w τ q b l (min β l)
lemma clipped_keep (ht : t≤τ) (hb : β≤lengthT z t) :
    clipped z b o w τ t β=j₀ o w τ t b (lengthT z t) β := by
  simp only [clipped,min_eq_left ht,min_eq_left hb]

lemma clipped_cut (ht : τ≤ t) :
    clipped z b o w τ t β=o*τ*gap b (lengthT z τ) (min β (lengthT z τ)) := by
  have he : sag w τ τ=0 := by simp [sag,angle]
  simp only [clipped,min_eq_right ht,j₀,he,sub_self,zero_mul,zero_add,mul_assoc]

namespace Side
variable (H : Side x y z k V b o w τ)
include H

lemma price (ht : τ≤ t) (hb : 0<β) (_he : β≤lengthT z t) :
    clipped z b o w τ t β≤(1-x/b^2)*gap b (lengthT z t) β := by
  rw [clipped_cut ht,show 1-x/b^2=o*τ by linarith [H.angle,mul_comm τ o]]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg H.front.le H.head)
  rcases le_total β (lengthT z τ) with h|h
  · rw [min_eq_left h]
    exact gap_mono H.base hb.le (lengthT_pos H.height _) h (lengthT_mono H.head ht z)
  rw [min_eq_right h,gap_same]
  exact gap_pos H.base (lengthT_pos H.height _) hb

theorem realize (ht : 0≤ t) (hb : 0<β) (he : β≤lengthT z t) :
    ∃ T,Second x y z (reach b β) (clipped z b o w τ t β) (gap b (lengthT z t) β) T := by
  rcases le_total t τ with h|h
  · rw [clipped_keep h he]
    exact ⟨_,(H.lower ⟨ht,h⟩ ⟨hb.le,he⟩).second⟩
  rcases le_total β (lengthT z τ) with hh|hh
  · simp only [clipped,min_eq_right h,min_eq_left hh]
    exact ⟨_,(H.lower ⟨H.head,le_rfl⟩ ⟨hb.le,hh⟩).second.relax le_rfl
      (gap_mono H.base hb.le (lengthT_pos H.height _) hh (lengthT_mono H.head h z))⟩
  have hr : reach b β≤V :=
    (reach_anti H.base (lengthT_pos H.height τ).le hh).trans_eq H.cross
  rw [clipped_cut h,min_eq_right hh,gap_same,mul_zero]
  exact ⟨_,(H.straight₁ ⟨(reach_pos H.base _).le,hr⟩).relax le_rfl
    (gap_pos H.base (lengthT_pos H.height t) hb)⟩
end Side

end PL01.Family.TwoQuery.Pattern
