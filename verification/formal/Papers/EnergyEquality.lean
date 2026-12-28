import Papers.EnergyPost
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Relative.Saturated
variable {p ℓ h k α β t e r s u v w η z a b d : ℝ} {κ : Param} {P : ℝ}

open Direct
variable {F G : Smooth E} {x y : E}

theorem equality (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
    (U : Admissible F p ℓ) (hx : 0<F.f x) (hh : h≠0)
    (hs : Step F.g h e x y) (hy : F.f y=factorSq p ℓ h e*F.f x) :
    ∃ η, Mark H e h η ∧ ‖F.g x‖^2=2*η*F.f x ∧ ‖F.g y‖^2=2*η*F.f y := by
  rcases lt_or_gt_of_ne hh with hh|hh
  · refine ⟨1,.inr (.inl ⟨.inl hh,rfl⟩),?_⟩
    simpa only [mul_one] using negative_energy H hh he U hs hy
  rcases le_or_gt h 1 with ht|ht
  · obtain ⟨a,C,hw,hu⟩ := tiny H he he' hh ht
    obtain ⟨G,T⟩ := lift H.valid C he U hx hw hs hy
    have B : Schedule.Small (param (C.inside H)) (adjusted a h) :=
      ⟨hu.1,hu.2.trans (le_add_of_nonneg_right (critical_zero_pos _).le)⟩
    refine ⟨p,.inl ⟨⟨hh,ht.trans (site H he he' (le_refl 0)).step.le⟩,rfl⟩,?_⟩
    exact T.both H C hu.1 H.hp'.le (B.energy_eq.trans (param_p _))
  have C := delay_shift H he he' ht.le
  obtain ⟨G,T⟩ := lift H.valid C he U hx (delay_works H he he' ht) hs hy
  obtain ⟨η,A,hη,hg⟩ := shifted_mark H he he' ht
  rw [familyAt_eq H C] at hg
  exact ⟨η,A,T.both H C (zero_lt_one.trans (C.hgt ht)) hη hg⟩

lemma rate_pos (H : Interior p ℓ) (he : 0≤e) (he' : e<1) (h : ℝ) :
    0<factorSq p ℓ h e := by
  rcases le_or_gt h 0 with hh|hh
  · rw [negative H.valid hh he]
    apply pow_pos
    rw [amp]
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr (by linarith only [hh]))
      (mul_nonneg (abs_nonneg _) he)
  rcases le_or_gt h 1 with ht|ht
  · rw [small_eq H.valid hh.le ht he he'.le]
    apply pow_pos
    rw [left,sub_pos]
    exact (mul_le_of_le_one_left H.hp.le
      ((mul_le_of_le_one_left (sub_nonneg.mpr he'.le) ht).trans (sub_le_self _ he))).trans_lt H.hp'
  rw [← sq_amplitude H.valid he]
  exact sq_pos_of_pos (positive_amp H he he' ht.le)

lemma rest (H : Valid p ℓ) (he : 0≤e) : factorSq p ℓ 0 e=1 := by
  rw [negative H le_rfl he]
  simp [amp]

end Relative.Saturated
end PL01.Family
