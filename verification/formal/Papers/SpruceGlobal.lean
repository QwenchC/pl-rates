import Papers.SpruceUpper
import Papers.SpruceBoards
import Papers.SpruceFalling
import Mathlib.Analysis.Convex.Deriv
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

theorem falling : Falling (Ioo (0:ℝ) 1) := by
  obtain ⟨ha,hb,hc,hd,he⟩ := pOrder
  have h₀ := Delta.panel.falling.join Gamma.panel.falling ha.le hb.le ⟨ha,by linarith⟩
  have h₁ := h₀.join Beta.panel.falling (ha.trans hb).le hc.le ⟨ha.trans hb,by linarith⟩
  have h₂ := h₁.join Alpha.panel.falling (by linarith) (by linarith) ⟨by linarith,by linarith⟩
  have h₃ := h₂.join Upper.panel.falling (by norm_num) (by norm_num) ⟨by norm_num,by norm_num⟩
  rwa [partI,inter_eq_right.mpr Ioo_subset_Icc_self] at h₃

theorem slope (hp : p∈Ioo (0:ℝ) 1) : HasDerivAt objective (-decay p) p :=
  (falling.slope p hp).hasDerivAt (isOpen_Ioo.mem_nhds hp)
lemma slope_eq (hp : p∈Ioo (0:ℝ) 1) : deriv objective p= -decay p := (slope hp).deriv
lemma falling_sign (hp : p∈Ioo (0:ℝ) 1) : deriv objective p<0 :=
  (slope_eq hp).trans_lt (neg_neg_of_pos (falling.pos p hp))

theorem decreasing : StrictAntiOn objective (Ioo (0:ℝ) 1) :=
  strictAntiOn_of_deriv_neg (convex_Ioo ..)
    (fun _ hp => (slope hp).continuousAt.continuousWithinAt)
    (fun _ hp => falling_sign (interior_subset hp))

theorem convex : StrictConvexOn ℝ (Ioo (0:ℝ) 1) objective := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Ioo ..)
    (fun _ hp => (slope hp).continuousAt.continuousWithinAt)
  rw [isOpen_Ioo.interior_eq]
  intro p hp q hq he
  rw [slope_eq hp,slope_eq hq]
  exact neg_lt_neg (falling.strict hp hq he)

theorem continuously_differentiable : ContDiffOn ℝ 1 objective (Ioo (0:ℝ) 1) := by
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n:=0) isOpen_Ioo).mpr
  refine ⟨fun _ hp => (slope hp).differentiableAt.differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  exact falling.cont.neg.congr (fun p hp => slope_eq hp)

end PL01.Family.TwoQuery.Slate
