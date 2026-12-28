import Papers.MatchedRange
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

lemma short_card (U : Inside κ 0 v) :
    Card κ 0 v (tangent κ 0 v) (stepAt κ 0 v) := by
  refine ⟨le_rfl,U.later,U.half,U.proj_pos,rfl,rfl,?_⟩
  rw [← sub_pos,small_step _ U.later U.edge]
  exact lowD_pos _ U.later U.edge

def priceAt (κ : Param) (p e h v : ℝ) :=
  (ratio κ 0 v + κ.a*tangent κ 0 v)/(1+κ.a)+p*h*e

lemma cost (H : Interior p ℓ) (U : Inside (param H) 0 v) (he : 0≤e)
    (hb : bill (param H) 0 e v≤0) :
    amplitude p ℓ (stepAt (param H) 0 v) e=
      priceAt (param H) p e (stepAt (param H) 0 v) v := by
  let K := param H
  let t := stepAt K 0 v
  let P := tangent K 0 v
  let r := (1-p)*ratio K 0 v+p*(P+t*e)
  have ht : 0<t := zero_lt_one.trans (short_card U).moves
  have h := witness H (short_card U) (mul_nonneg ht.le he)
    (sub_nonpos.mp hb) (.inl rfl) (show r=_ from rfl)
  rw [mul_div_cancel_left₀ _ ht.ne'] at h
  have hr : 0<r := add_pos
    (mul_pos (sub_pos.mpr H.hp') (ratio_pos ..))
    (mul_pos H.hp (add_pos_of_pos_of_nonneg U.proj_pos (mul_nonneg ht.le he)))
  rw [amplitude,h.cost,Real.sqrt_sq hr.le]
  change (1-p)*ratio K 0 v+p*(P+t*e)=
    (ratio K 0 v+K.a*P)/(1+K.a)+p*t*e
  have hp : K.a=p/(1-p) := rfl
  have := sub_pos.mpr H.hp'
  rw [hp]
  field_simp
  ring

variable (H : Interior p ℓ) (he : 0≤e) (he' : e<1)
include he he'

lemma first_range (hh : h∈Ioo 1 (steps H e 0)) :
    ∃ v∈Ioo 0 (terminal H e 0), stepAt (param H) 0 v=h := by
  obtain ⟨hu,_,ht⟩ := (site H he he' (le_refl 0)).spec he he'
  have hd := small_step _ hu.1 hu.2
  rw [ht] at hd
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hu.1.le
    ((lowD_cont (param H)).mono (Icc_subset_Icc_right hu.2))
    (show h-1 ∈ Icc _ _ by rw [lowD_start,← hd];constructor <;> linarith only [hh.1,hh.2])
  have hv0 := lt_of_le_of_ne hv.1 (by
    intro heq; rw [← heq,lowD_start] at hv';linarith only [hv',hh.1])
  have hv1 := lt_of_le_of_ne hv.2 (by
    intro heq; rw [heq,← hd] at hv';linarith only [hv',hh.2])
  exact ⟨v,⟨hv0,hv1⟩,by linarith only [small_step _ hv0 (hv.2.trans hu.2),hv']⟩

theorem short_formula (hh : h∈Ioo 1 (steps H e 0)) :
    ∃! v : ℝ, v∈Ioo 0 (terminal H e 0) ∧ stepAt (param H) 0 v=h ∧
      amplitude p ℓ h e=priceAt (param H) p e h v := by
  obtain ⟨hu,hb,_⟩ := (site H he he' (le_refl 0)).spec he he'
  obtain ⟨v,hv,rfl⟩ := first_range H he he' hh
  have B : v∈Ioc 0 (root (param H) 0) := ⟨hv.1,hv.2.le.trans hu.2⟩
  have R := (bill_mono _ (le_refl _) he B hu hv.2).trans_eq hb
  exact ⟨v,⟨hv,rfl,cost H ⟨le_rfl,B.1,B.2⟩ he R.le⟩,fun y hy =>
    (step_mono _ (le_refl _)).injOn ⟨hy.1.1,hy.1.2.le.trans hu.2⟩ B hy.2.1⟩

end Relative.Direct
end PL01.Family
