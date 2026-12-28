import Papers.ElmShortMid
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
namespace Alpha.Runs
variable {v : ℝ → Point cfg} {s : ℝ} (H : Runs v s)
include H
lemma good (he : 0< s) (hs : 0≤(atE v s).s) : (atE v s).Good := by
  have hb : 0<(atE v s).notX := H.notX_pos
  have ht : 0<(atE v s).next := H.next_pos
  have hh : 0<(atE v s).head := H.head_pos
  have hu : 0<(atE v s).oneB := H.oneB_pos
  exact ⟨he,H.x_pos,sub_pos.mp hb,sub_pos.mp hu,H.C_pos,H.S_pos,H.alpha_pos,H.beta_pos,
    H.t_pos,sub_pos.mp ht,(sub_pos.mp (show 0<(atE v s).post from H.post_pos)).le,
    hs,sub_pos.mp hh,H.d_pos⟩
theorem root (he : 0< s) (hs : 0≤(atE v s).s) : ((atE v s).row false).Root := by
  have M := H.good he hs
  exact M.full H.eq0 H.eq1.ge (.inr H.eq1)
    (sub_pos.mp (show 0<(atE v s).wide from H.wide_pos)).le
    H.eq2 H.eq3 H.eq4 H.eq5
end Alpha.Runs

end PL01.Family.TwoQuery.Slate
