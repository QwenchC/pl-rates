import Papers.FlaxRecord
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace Alpha.Data.Good
variable {Y : Data} (H : Y.Good)
include H
lemma short_zero (M : (Y.row true).Root) (hs : Y.s=0) :
    Y.G.res0=0 ∧ Y.G.res1=0 ∧ Y.G.res2=0 ∧ Y.G.res3=0 ∧ Y.G.res4=0 ∧ Y.G.res5=0 := by
  have h := M.match₀
  change Y.S-Y.d*Y.x-Y.B-f₀ Y.x Y.alpha Y.alpha/Y.e^2=0 at h
  rw [f₀,gap_same,mul_zero,zero_div,sub_zero,mul_comm Y.d] at h
  exact ⟨h,hs,Y.shortQ.symm.trans (sub_eq_zero.mpr M.value),
    H.shortYY.symm.trans (sub_eq_zero.mpr M.yy),
    H.shortZZ.symm.trans (sub_eq_zero.mpr M.zz),H.shortXY.symm.trans (sub_eq_zero.mpr M.xy)⟩
lemma full_zero (M : (Y.row false).Root) (hs : 0<Y.s) :
    Y.res0=0 ∧ Y.res1=0 ∧ Y.res2=0 ∧ Y.res3=0 ∧ Y.res4=0 ∧ Y.res5=0 := by
  have hg : 0<(Y.row false).g := div_pos H.y H.k
  have hh := M.active.resolve_left (mul_pos hg (show 0<(Y.row false).s from hs)).ne'
  exact ⟨H.zero_eq.trans M.match₀,H.margin_eq.trans (sub_eq_zero.mpr hh),
    (eqQ (Y:=Y)).symm.trans (sub_eq_zero.mpr M.value),
    H.eqYY.symm.trans (sub_eq_zero.mpr M.yy),
    H.eqZZ.symm.trans (sub_eq_zero.mpr M.zz),H.eqXY.symm.trans (sub_eq_zero.mpr M.xy)⟩

lemma short_system (M : (Y.row true).Root) (hs : Y.s=0) :
    Gamma.system.real Gamma.cfg.n Y.e Y.v=0 := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := H.short_zero M hs
  funext i
  change Fin 6 at i
  change Expr.eval exactR _ (Gamma.system i.val)=0
  rw [← numeric_eq]
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  exact hf
lemma full_system (M : (Y.row false).Root) (hs : 0<Y.s) :
    Alpha.system.real Alpha.cfg.n Y.e Y.v=0 := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := H.full_zero M hs
  funext i
  change Fin 6 at i
  change Expr.eval exactR _ (Alpha.system i.val)=0
  rw [← numeric_eq]
  fin_cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  exact hf
end Alpha.Data.Good

end PL01.Family.TwoQuery.Slate
