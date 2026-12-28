import Papers.DirectEnd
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

variable (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
include he he'

lemma locate (hz : 0≤z) (hh : h∈Icc (1:ℝ) 2)
    (hu : critical (familyAt H e h) z≤offset p ℓ e h) : ∃ k≤h, Site H e z k := by
  have h0 : offset p ℓ e 1≤critical (familyAt H e 1) z := by
    rw [offset_at_one (delay_shift H he he' le_rfl)]
    exact (critical_pos _ hz).le
  have U := ((offset_cont H he he').sub ((effective_track H he he').span_at hz)).mono
    (Icc_subset_Icc_right hh.2)
  obtain ⟨k,hk,hk'⟩ := intermediate_value_Icc hh.1 U
    (show (0:ℝ)∈Icc _ _ from ⟨sub_nonpos.mpr h0,sub_nonneg.mpr hu⟩)
  have hd := sub_eq_zero.mp hk'
  exact ⟨k,hk.2,hz,span_gt H he he' hk.1 hz hd,hd⟩

lemma available (hz : 0≤z) : ∃ h, Site H e z h := by
  obtain ⟨h,_,S⟩ := locate H he he' hz (right_mem_Icc.mpr one_le_two)
    ((critical_lt_one (familyAt H e 2) hz).le.trans
      (offset_at_two (delay_shift H he he' one_le_two)))
  exact ⟨h,S⟩

omit he he' in
def steps (H : Interior p ℓ) (e z : ℝ) :=
  if A : 0≤e ∧ e<1 ∧ 0≤z then (available H A.1 A.2.1 A.2.2).choose else 1

theorem site (hz : 0≤z) : Site H e z (steps H e z) := by
  rw [steps,dite_eq_left (And.intro he (And.intro he' hz))]
  exact (available H he he' hz).choose_spec

lemma steps_mem (hz : 0≤z) : steps H e z∈Ioo 1 (stop (param H) e) := by
  have R := site H he he' hz
  exact ⟨R.step,(stop_iff _ he he' R.step.le).mpr (R.strict he he')⟩

lemma steps_order : StrictMonoOn (steps H e) (Ici 0) := by
  intro x hx y hy hxy
  have A := site H he he' hy
  have B := steps_mem H he he' hy
  have ht : critical (familyAt H e (steps H e y)) x<offset p ℓ e (steps H e y) := by
    rw [A.span]
    exact critical_mono _ hx hy hxy
  obtain ⟨k,hk,S⟩ := locate H he he' hx ⟨B.1.le,B.2.le.trans (stop_le (param H) he he')⟩ ht.le
  rw [(site H he he' hx).only he he' S]
  exact lt_of_le_of_ne hk fun heq => ht.ne (heq ▸ S.span.symm)

lemma invert_steps (hh : h∈Ico (steps H e 0) (stop (param H) e)) :
    ∃ z∈Ici (0:ℝ), steps H e z=h := by
  have H0 := site H he he' (le_refl 0)
  have A := H0.step.trans_le hh.1
  have B : offset p ℓ e h<boundary (familyAt H e h) :=
    (gap_eq H he he' A).mp ((stop_iff _ he he' A.le).mp hh.2)
  have C : critical (familyAt H e h) 0 ≤ offset p ℓ e h := by
    by_contra! hn
    have U := ((offset_cont H he he').sub
      ((effective_track H he he').span_at (le_refl 0))).mono
      (Icc_subset_Icc A.le (stop_le (param H) he he'))
    have L : boundary (familyAt H e (stop (param H) e))≤offset p ℓ e (stop (param H) e) :=
      le_of_not_gt fun h' => (stop_spec (param H) he he').2.not_lt
        ((gap_eq H he he' (stop_spec (param H) he he').1).mpr h')
    obtain ⟨k,hk,hk'⟩ := intermediate_value_Icc hh.2.le U
      (show (0:ℝ)∈Icc _ _ from ⟨sub_nonpos.mpr hn.le,
        sub_nonneg.mpr ((critical_lt _ (le_refl 0)).le.trans L)⟩)
    have S : Site H e 0 k := ⟨le_rfl,A.trans_le hk.1,sub_eq_zero.mp hk'⟩
    have hk0 := S.only he he' H0
    have ht := le_antisymm hk.1 (hk0.le.trans hh.1)
    exact hn.ne (ht ▸ S.span)
  obtain ⟨z,⟨hz,hz'⟩,_⟩ := solve_critical _ C B
  exact ⟨z,hz,(site H he he' hz).only he he' ⟨hz,A,hz'.symm⟩⟩

end Relative.Direct
end PL01.Family
