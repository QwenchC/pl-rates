import Papers.DirectFit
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

lemma paid (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (hh : 1≤h) :
    delay p ℓ e h*amplitude p ℓ h e=h*e :=
  div_mul_cancel₀ _ (positive_amp H he he' hh).ne'

lemma step_lt_one (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
    (hh : h∈Ioo 1 (stop (param H) e)) :
    adjusted (delay p ℓ e h) h-1≤1 :=
  ((gap_eq H he he' hh.1).mp ((stop_iff _ he he' hh.1.le).mp hh.2)).le.trans
    (boundary_lt _).le

namespace Fit
variable {H : Interior p ℓ} (A : Fit H e h z v) (he : 0≤e) (he' : e<1)
  (hh : h∈Ioo 1 (stop (param H) e))
include A he he' hh


def pattern (A : Fit H e h z v) (he : 0≤e) (he' : e<1)
    (hh : h∈Ioo 1 (stop (param H) e)) :
    Pattern (param ((delay_shift H he he' hh.1.le).inside H))
      (adjusted (delay p ℓ e h) h-1) (amplitude p ℓ h e) := by
  have hw : (1-delay p ℓ e h)*amplitude p ℓ h e=amplitude p ℓ h e-h*e := by
    rw [sub_mul,one_mul,paid H he he' hh.1.le]
  apply (A.card hh.1).stretch H (delay_shift H he he' hh.1.le) (step_lt_one H he he' hh)
  · rw [hw]
    exact le_sub_iff_add_le.mpr (A.bounds hh.1 he).1
  · rw [hw]
    exact A.poly hh.1 he
  rw [hw]
  exact A.split hh.1 he

lemma normal :
    (A.pattern he he' hh).sumAng=angle (param H) z v+arctan z := by
  have ha := delay_shift H he he' hh.1.le
  change angle (param (ha.inside H)) z v+arctan z=_
  rw [ha.scaled_angle H]

theorem model :
    ∃ (F : Smooth Plane) (x y : Plane),
      Touch F p ℓ h (h*e) (amplitude p ℓ h e)
       (cos (angle (param H) z v+arctan z)) (energyAt (param H) z) x y := by
  have ha := delay_shift H he he' hh.1.le
  obtain ⟨G,x,y,T⟩ := shifted_face H ha (A.pattern he he' hh)
  rw [paid H he he' hh.1.le,A.normal he he' hh] at T
  exact ⟨G,x,y,T⟩

end Fit

theorem terminal_support (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
    (hh : h∈Ioo 1 (stop (param H) e)) :
    ∃ z v, Fit H e h z v ∧ ∃ (F : Smooth Plane) (x y : Plane),
      Touch F p ℓ h (h*e) (amplitude p ℓ h e)
       (cos (angle (param H) z v+arctan z)) (energyAt (param H) z) x y := by
  obtain ⟨z,v,A⟩ := fit_exists H he he' hh
  exact ⟨z,v,A,A.model he he' hh⟩

end Relative.Direct
end PL01.Family
