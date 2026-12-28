import Papers.ElmShortMid
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
namespace Gamma.Runs
variable {v : ℝ → Point cfg} {s : ℝ} (H : Runs v s)
include H
def common (v : ℝ → Point cfg) (s : ℝ) : Alpha.Data :=
  ⟨s,v s⟩

lemma good (he : 0< s) (hp : 0≤(atE v s).post) : (common v s).Good := by
  have hb : 0<(atE v s).notX := H.notX_pos
  have ht : 0<(atE v s).next := H.next_pos
  have hh : 0<(atE v s).head := H.head_pos
  have hu : 0<(atE v s).oneB := H.oneB_pos
  exact ⟨he,H.x_pos,sub_pos.mp hb,sub_pos.mp hu,H.C_pos,H.S_pos,H.alpha_pos,H.beta_pos,
    H.t_pos,sub_pos.mp ht,sub_nonneg.mp hp,
    H.eq1.ge,sub_pos.mp hh,H.d_pos⟩
theorem root (he : 0< s) (hp : 0≤(atE v s).post) (hn : 0≤(atE v s).narrow) : ((common v s).row true).Root := by
  have M := H.good he hp
  exact M.short H.eq0 H.eq1 ((M.L_start H.eq1).ge.trans (sub_nonneg.mp hn))
    (le_of_lt (show 0<(atE v s).rebate from H.rebate_pos)) H.eq2 H.eq3 H.eq4 H.eq5
end Gamma.Runs

end PL01.Family.TwoQuery.Slate
