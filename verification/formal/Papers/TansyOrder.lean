import Papers.TansySigns
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

lemma stepInterior : pStep∈Ioo (0:ℝ) 1 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := pOrder
  exact ⟨by linarith,by linarith⟩
lemma conversion : coordinate pStep=Alpha.mark :=
  coord_ratio (ordered.1.trans (ordered.2.1.trans (ordered.2.2.1.trans ordered.2.2.2.1))).le

theorem first_shorter (hp : p∈Ioo (0:ℝ) pStep) : firstStep p< nextStep p := by
  have hi : p∈Ioo (0:ℝ) 1 := ⟨hp.1,hp.2.trans stepInterior.2⟩
  have he := (coordinate_strict hi stepInterior hp.2).trans_eq conversion
  rw [← sub_neg,separation_eq hi,chosen,ite_eq_left (hp.2.trans pOrder.2.2.2.2).le,lowChart]
  exact step_low ⟨coordinate_pos hp.1 hi.2,he.le⟩ he

theorem step_equal : firstStep pStep=nextStep pStep := by
  have h : pStep∈partI p₁ (1/2) := ⟨⟨pOrder.2.2.2.1.le,pOrder.2.2.2.2.le⟩,stepInterior⟩
  rw [← sub_eq_zero,separation_eq stepInterior,fourthMatch h,Alpha.step_eq (aBound h),conversion]
  exact Alpha.vanishes

theorem first_longer (hp : p∈Ioo pStep 1) : nextStep p<firstStep p := by
  have hi : p∈Ioo (0:ℝ) 1 := ⟨stepInterior.1.trans hp.1,hp.2⟩
  rw [← sub_pos,separation_eq hi]
  rcases le_total p (1/2) with h|h
  · have ht : p∈partI p₁ (1/2) := ⟨⟨(pOrder.2.2.2.1.trans hp.1).le,h⟩,hi⟩
    rw [fourthMatch ht,Alpha.step_eq (aBound ht)]
    exact Alpha.atMark.right _ (Alpha.domain (aBound ht))
      (conversion.symm.trans_lt (coordinate_strict stepInterior hi hp.1))
  have ht : p∈partI (1/2) 1 := ⟨⟨h,hp.2.le⟩,hi⟩
  rw [lastMatch ht]
  exact Upper.step_positive (uBound ht)

theorem step_unique (hp : p∈Ioo (0:ℝ) 1) : firstStep p=nextStep p ↔ p=pStep := by
  refine ⟨fun he => ?_,fun he => he.symm ▸ step_equal⟩
  rcases lt_trichotomy p pStep with h|h|h
  · exact ((first_shorter ⟨hp.1,h⟩).ne he).elim
  · exact h
  exact ((first_longer ⟨h,hp.2⟩).ne' he).elim

end PL01.Family.TwoQuery.Slate
