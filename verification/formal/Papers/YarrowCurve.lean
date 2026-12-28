import Papers.YarrowSeam
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

def leftEnd := Delta.mark/2
def rightEnd := (Delta.mark+Gamma.mark)/2
lemma ends : 0<leftEnd ∧ leftEnd<Delta.mark ∧ Delta.mark<rightEnd ∧ rightEnd<Gamma.mark := by
  unfold leftEnd rightEnd
  have h := ordered
  exact ⟨half_pos h.1,half_lt_self h.1,by linarith [h.2.1],by linarith [h.2.1]⟩

lemma second_continuous : ContinuousOn (deriv gradient) (Icc leftEnd rightEnd) := by
  obtain ⟨ha,hb,hc,hd⟩ := ends
  have hl : ContinuousOn (deriv gradient) (Icc leftEnd Delta.mark) := by
    have hi (z) (hz : z∈Icc leftEnd Delta.mark) : z∈Ioc (0:ℝ) Delta.mark := ⟨ha.trans_le hz.1,hz.2⟩
    apply ContinuousOn.congr (f:=deriv Delta.readrate) _ (fun z hz => left_formula (hi z hz))
    exact fun z hz => (left_smooth (hi z hz)).deriv.continuousAt.continuousWithinAt
  have hr : ContinuousOn (deriv gradient) (Icc Delta.mark rightEnd) := by
    have hi (z) (hz : z∈Icc Delta.mark rightEnd) : z∈Ico Delta.mark Gamma.mark :=
      ⟨hz.1,hz.2.trans_lt hd⟩
    apply ContinuousOn.congr (f:=deriv Gamma.readrate) _ (fun z hz => right_formula (hi z hz))
    exact fun z hz => (right_smooth ⟨hz.1,hz.2.trans hd.le⟩).deriv.continuousAt.continuousWithinAt
  rw [← Icc_union_Icc_eq_Icc hb.le hc.le]
  exact hl.union_of_isClosed hr isClosed_Icc isClosed_Icc

theorem smooth_gradient : ContDiffOn ℝ 1 gradient (Ioo leftEnd rightEnd) := by
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n:=0) isOpen_Ioo).mpr
  refine ⟨fun y hy => (gradient_diff ?_).differentiableWithinAt,by simp,?_⟩
  · exact ⟨ends.1.trans hy.1,hy.2.trans ends.2.2.2⟩
  rw [contDiffOn_zero]
  exact second_continuous.mono Ioo_subset_Icc_self

theorem third_excluded : ¬DifferentiableAt ℝ (deriv gradient) Delta.mark := by
  intro hh
  obtain ⟨ha,hb,hc,hd⟩ := ends
  have hl := deriv_agree hb (f:=deriv gradient) (g:=deriv Delta.readrate)
    (fun _ h => left_formula ⟨ha.trans_le h.1,h.2⟩) (right_mem_Icc.mpr hb.le) hh
    (left_smooth ⟨ordered.1,le_rfl⟩).deriv.differentiableAt
  have hr := deriv_agree hc (f:=deriv gradient) (g:=deriv Gamma.readrate)
    (fun _ h => right_formula ⟨h.1,h.2.trans_lt hd⟩) (left_mem_Icc.mpr hc.le) hh
    (right_smooth ⟨le_rfl,ordered.2.1.le⟩).deriv.differentiableAt
  linarith [CornerThreeD.bound.1,CornerThreeG.bound.2]

end PL01.Family.TwoQuery.Slate.Boundary
