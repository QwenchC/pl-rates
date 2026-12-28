import Papers.OasisAngles
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {x : ℝ} {v : ℝ → Point Upper.cfg} {Y : Upper.Data}
namespace Upper.Data.Good
variable (H : Y.Good)
include H

lemma entry_sq : Y.row.V^2=Y.e^4*Y.v2 := by
  rw [← H.frame.east.left,reach_sq H.frame.pw]
  change 1/(1/(Y.e^2*Y.W1)^2+Y.tau^2)=_
  rw [mul_pow,show 1/((Y.e^2)^2*Y.W1^2)=(1/Y.W1^2)/Y.e^4 by ring,
    H.W1sq,Data.v2]
  have he := H.pos
  have hb := H.B
  have hz := H.Z
  have hh := H.tau
  field_simp
lemma pair₀ : Pattern.reach Y.row.W Y.row.s^2=Y.e^2*Y.P0 := by
  rw [← (H.frame.west H.leave).mid,reach_sq one_pos]
  change 1/(1/1^2+(Y.L0/Y.e)^2)=_
  have he := H.pos
  have hl := H.L0
  rw [Data.P0];field_simp
lemma pair₁ : Pattern.reach Y.row.w Y.row.t^2=Y.e^4*Y.P1 := by
  rw [← H.frame.east.mid,reach_sq H.eb]
  change 1/(1/(Y.e*Y.B)^2+(Y.L1/Y.e^2)^2)=_
  have he := H.pos
  have hb := H.B
  have hl := H.L1
  rw [Data.P1];field_simp
lemma first_sq : Pattern.reach Y.row.W (1/Y.row.z)^2=Y.e^4*Y.v2 :=
  (congrArg (fun x : ℝ => x^2) (H.frame.west H.leave).left).trans H.entry_sq
lemma second_sq : Pattern.reach Y.row.w Y.row.τ^2=Y.e^4*Y.v2 :=
  (congrArg (fun x : ℝ => x^2) H.frame.east.left).trans H.entry_sq
lemma turn₀ : Pattern.reach 1 Y.row.L^2=Y.e^2*Y.P0 := by
  rw [(H.frame.west H.leave).mid,H.pair₀]
lemma turn₁ : Pattern.reach Y.row.b Y.row.l^2=Y.e^4*Y.P1 := by rw [H.frame.east.mid,H.pair₁]
lemma end₀ : Pattern.reach 1 Y.row.α^2=Y.R2 := H.frame.Rsq
lemma end₁ : Pattern.reach Y.row.b Y.row.β^2=Y.e^2*Y.r2 := H.frame.rsq
end Upper.Data.Good

end PL01.Family.TwoQuery.Slate
