import Papers.DirectShort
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

structure Fit (H : Interior p ℓ) (e h z v : ℝ) : Prop where
  arc : Inside (param H) z v
  time : stepAt (param H) z v=h
  enough : tangent (param H) z v+h*e≤ratio (param H) z v
  full : z=0 ∨ tangent (param H) z v+h*e=ratio (param H) z v

section
variable (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
include he he'

theorem fit_exists (hh : h∈Ioo 1 (stop (param H) e)) :
    ∃ z v, Fit H e h z v := by
  rcases lt_or_ge h (steps H e 0) with hu|hu
  · obtain ⟨u,hb,_⟩ := (site H he he' (le_refl 0)).spec he he'
    obtain ⟨v,hv,rfl⟩ := first_range H he he' ⟨hh.1,hu⟩
    have B : v∈Ioc 0 (root (param H) 0) := ⟨hv.1,hv.2.le.trans u.2⟩
    have R := (bill_mono _ (le_refl _) he B u hv.2).trans_eq hb
    exact ⟨0,v,⟨le_rfl,B.1,B.2⟩,rfl,sub_nonpos.mp R.le,.inl rfl⟩
  obtain ⟨z,hz,rfl⟩ := invert_steps H he he' ⟨hu,hh.2⟩
  obtain ⟨⟨hx,hy⟩,hb,ht⟩ := (site H he he' hz).spec he he'
  rw [bill,ht,sub_eq_zero] at hb
  exact ⟨z,_,⟨hz,hx,hy⟩,ht,hb.le,.inr hb⟩

end
namespace Fit
variable {H : Interior p ℓ} (A : Fit H e h z v) (hh : 1<h) (he : 0≤e)
include A hh

lemma card : Card (param H) z v (tangent (param H) z v) h :=
  ⟨A.arc.base,A.arc.later,A.arc.half,A.arc.proj_pos,rfl,A.time.symm,hh⟩

include he

lemma value : amplitude p ℓ h e=(1-p)*ratio (param H) z v+
    p*(tangent (param H) z v+h*e) := by
  have ht := zero_lt_one.trans hh
  have hw := mul_nonneg ht.le he
  have W := witness H (A.card hh) hw A.enough A.full rfl
  rw [mul_div_cancel_left₀ _ ht.ne'] at W
  rw [amplitude,W.cost,Real.sqrt_sq W.supports.r0]

lemma bounds :
    tangent (param H) z v+h*e ≤ amplitude p ℓ h e ∧
    amplitude p ℓ h e ≤ ratio (param H) z v := by
  constructor
  · linarith only [A.value hh he,mul_nonneg (sub_nonneg.mpr H.hp'.le)
      (sub_nonneg.mpr A.enough)]
  linarith only [A.value hh he,mul_le_mul_of_nonneg_left A.enough H.hp.le]

lemma poly : ratio (param H) z v=amplitude p ℓ h e+(param H).a*
    (amplitude p ℓ h e-h*e-tangent (param H) z v) := by
  rw [show (param H).a=p/(1-p) from rfl]
  have := sub_pos.mpr H.hp'
  field_simp
  linarith only [A.value hh he]

lemma split : z*(amplitude p ℓ h e-h*e-tangent (param H) z v)=0 := by
  rcases A.full with hz|hu
  · rw [hz,zero_mul]
  rw [A.value hh he,← hu]
  ring

end Fit

end Relative.Direct
end PL01.Family
