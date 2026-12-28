import Papers.YarrowCross
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}

theorem exact_rate :
    deriv Delta.readrate Delta.mark=deriv Gamma.readrate Delta.mark := by
  let M := fderiv ℝ energy (input image Delta.mark)
  have h : HasFDerivAt energy M (input image Delta.mark) := inputOK.hasFDerivAt
  have hh := h.comp_hasDerivAt Delta.mark difference
  rw [origin] at h
  have hi := h.comp_hasDerivAt Delta.mark input_diff.hasDerivAt
  have hl := half_lt_self ordered.1
  have hr := ordered.2.1
  have hd := deriv_agree hl (x:=Delta.mark) (f:=energy ∘ input image) (g:=Delta.readrate)
    (fun _ hu => low_value ⟨(half_pos ordered.1).trans_le hu.1,hu.2⟩)
    (right_mem_Icc.mpr hl.le) hh.differentiableAt base.germ_rate.differentiableAt
  have hg := deriv_agree hr (x:=Delta.mark) (f:=energy ∘ input Gamma.path) (g:=Gamma.readrate)
    (fun _ hu => high_value hu) (left_mem_Icc.mpr hr.le) hi.differentiableAt
    (Gamma.readrate_an (Gamma.domain ⟨le_rfl,hr.le⟩)).differentiableAt
  exact hd.symm.trans (hh.deriv.trans (hi.deriv.symm.trans hg))

end PL01.Family.TwoQuery.Slate.Boundary
