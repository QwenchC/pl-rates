import Papers.YarrowPrice
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

lemma left_smooth (hu : u∈Ioc (0:ℝ) Delta.mark) :
    AnalyticAt ℝ Delta.readrate u := Delta.readrate_an (Delta.domain (Ioc_subset_Icc_self hu))
lemma right_smooth (hu : u∈Icc Delta.mark Gamma.mark) :
    AnalyticAt ℝ Gamma.readrate u := Gamma.readrate_an (Gamma.domain hu)

lemma gradient_at :
    HasDerivAt gradient (deriv Delta.readrate Delta.mark) Delta.mark := by
  have h₀ := ordered.1
  have h₁ := ordered.2.1
  have h₂ := half_lt_self h₀
  have hl : HasDerivWithinAt gradient (deriv Delta.readrate Delta.mark)
      (Icc (Delta.mark/2) Delta.mark) Delta.mark :=
    (left_smooth ⟨h₀,le_rfl⟩).differentiableAt.hasDerivAt.hasDerivWithinAt.congr
      (fun _ hu => gradient_D ⟨(half_pos h₀).trans_le hu.1,hu.2⟩) (gradient_D ⟨h₀,le_rfl⟩)
  have hr : HasDerivWithinAt gradient (deriv Gamma.readrate Delta.mark)
      (Icc Delta.mark Gamma.mark) Delta.mark :=
    (right_smooth ⟨le_rfl,h₁.le⟩).differentiableAt.hasDerivAt.hasDerivWithinAt.congr
      (fun _ hu => gradient_G hu) (gradient_G ⟨le_rfl,h₁.le⟩)
  rw [← exact_rate] at hr
  apply (hl.union hr).hasDerivAt
  rw [Icc_union_Icc_eq_Icc h₂.le h₁.le]
  exact Icc_mem_nhds h₂ h₁

lemma gradient_diff (hu : u∈Ioo (0:ℝ) Gamma.mark) :
    DifferentiableAt ℝ gradient u := by
  rcases lt_trichotomy u Delta.mark with h|rfl|h
  · apply (left_smooth ⟨hu.1,h.le⟩).differentiableAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hu.1 h] with y hy using gradient_D ⟨hy.1,hy.2.le⟩
  · exact gradient_at.differentiableAt
  apply (right_smooth ⟨h.le,hu.2.le⟩).differentiableAt.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h hu.2] with y hy using gradient_G (Ioo_subset_Icc_self hy)

lemma left_formula (hu : u∈Ioc (0:ℝ) Delta.mark) :
    deriv gradient u=deriv Delta.readrate u :=
  deriv_agree ((half_lt_self hu.1).trans_le hu.2)
    (fun _ h => gradient_D ⟨(half_pos hu.1).trans_le h.1,h.2⟩)
    ⟨(half_lt_self hu.1).le,hu.2⟩ (gradient_diff ⟨hu.1,hu.2.trans_lt ordered.2.1⟩)
    (left_smooth hu).differentiableAt
lemma right_formula (hu : u∈Ico Delta.mark Gamma.mark) :
    deriv gradient u=deriv Gamma.readrate u :=
  deriv_agree ordered.2.1 (fun _ h => gradient_G h) ⟨hu.1,hu.2.le⟩
    (gradient_diff ⟨ordered.1.trans_le hu.1,hu.2⟩)
    (right_smooth ⟨hu.1,hu.2.le⟩).differentiableAt

end PL01.Family.TwoQuery.Slate.Boundary
