import Papers.SpruceHalf
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

theorem analytic_half : AnalyticAt ℝ objective (1/2) := by
  have h : 1/2∈partI p₁ (1/2) :=
    ⟨⟨(pOrder.2.2.2.1.trans pOrder.2.2.2.2).le,le_rfl⟩,by norm_num,by norm_num⟩
  apply (Alpha.panel.data _ h).value.congr
  filter_upwards [JoinHalf.nearby] with x hx using congrArg Chart.Q hx.symm

theorem piecewise (hp : p∈Ioo (0:ℝ) 1) (h₃ : p≠p₃) (h₂ : p≠p₂) (h₁ : p≠p₁) :
    AnalyticAt ℝ objective p := by
  rcases lt_or_gt_of_ne h₃ with h|h
  · exact Delta.panel.inner ⟨hp.1,h⟩
  rcases lt_or_gt_of_ne h₂ with i|i
  · exact Gamma.panel.inner ⟨h,i⟩
  rcases lt_or_gt_of_ne h₁ with j|j
  · exact Beta.panel.inner ⟨i,j⟩
  rcases lt_trichotomy p (1/2) with k|rfl|k
  · exact Alpha.panel.inner ⟨j,k⟩
  · exact analytic_half
  exact Upper.panel.inner ⟨k,hp.2⟩

theorem shape_of_value :
    StrictAntiOn objective (Ioo (0:ℝ) 1) ∧
    StrictConvexOn ℝ (Ioo (0:ℝ) 1) objective ∧
    ContDiffOn ℝ 1 objective (Ioo (0:ℝ) 1) ∧
    AnalyticOnNhd ℝ objective (Ioo (0:ℝ) 1 \ {p₃,p₂,p₁}) := by
  refine ⟨decreasing,convex,continuously_differentiable,?_⟩
  intro x hx
  simp only [Set.mem_sdiff,mem_insert_iff,mem_singleton_iff,not_or] at hx
  exact piecewise hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

end PL01.Family.TwoQuery.Slate
