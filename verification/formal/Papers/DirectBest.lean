import Papers.TransferPattern
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Direct
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

def alignedCos (H : Interior p ℓ) (e z : ℝ) :=
  cos (angle (param H) z (terminal H e z)+arctan z)

variable (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
include he he'

lemma compare_cos (hz : 0≤z) :
    alignedCos H e z=crossingCos (familyAt H e (steps H e z)) z := by
  have ha := delay_shift H he he' (site H he he' hz).step.le
  rw [alignedCos,terminal,endAt,crossingCos,familyAt_eq H ha,ha.scaled_angle H]

lemma align (hz : 0<z) (hc : alignedCos H e z=e) : Aligned H e (steps H e z) z := by
  have R := site H he he' hz.le
  exact ⟨R.step,hz,R.span,(compare_cos H he he' hz.le).symm.trans hc⟩

lemma from_aligned (B : Aligned H e h z) :
    steps H e z=h ∧ alignedCos H e z=e := by
  have ht := (site H he he' B.pos.le).only he he' ⟨B.pos.le,B.step,B.span⟩
  refine ⟨ht,?_⟩
  rw [compare_cos H he he' B.pos.le,ht,B.turn]

theorem unique_alignment : ∃! z, 0<z ∧ alignedCos H e z=e := by
  obtain ⟨h,_,z,_,B⟩ := aligned_exists H he he'
  refine ⟨z,⟨B.pos,(from_aligned H he he' B).2⟩,?_⟩
  rintro y ⟨hy,hc⟩
  have R : (steps H e y,y)=(h,z) :=
    (aligned_unique H he he').unique (align H he he' hy hc) B
  exact congrArg Prod.snd R

theorem best_step (hz : 0<z) (hc : alignedCos H e z=e) :
    Best p ℓ e (steps H e z) ∧
    factorSq p ℓ (steps H e z) e=(ratio (param H) z (terminal H e z))^2 := by
  refine ⟨(align H he he' hz hc).best he he',?_⟩
  rw [← sq_amplitude H.valid he,((site H he he' hz.le).data he he').2]
  rfl

theorem best_fit (hz : 0<z) :
    Fit H e (steps H e z) z (terminal H e z) := by
  obtain ⟨⟨hx,hy⟩,hb,ht⟩ := (site H he he' hz.le).spec he he'
  rw [bill,ht,sub_eq_zero] at hb
  exact ⟨⟨hz.le,hx,hy⟩,ht,hb.le,.inr hb⟩


end Relative.Direct
end PL01.Family
