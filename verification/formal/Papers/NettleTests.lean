import Papers.NettleFee
import Papers.NettleTangent
import Papers.NettleFacts
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Motion
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
variable {X : Chart}
variable {Y : Alpha.Data} {off : Bool}
variable {t s u v x : ℝ} {b : Bool}
namespace Slide
variable (H : Y.Good)
include H

def tested (Y : Alpha.Data) (s : ℝ) := ∀ t∈Icc (0:ℝ) 1,sideTest (row Y s t)
lemma testedG (T : (Y.row true).Root) (hk : Y.k≤Y.alpha) (h : proofG Y) : tested Y 0 := by
  intro t ht
  have hx := between (Y:=Y) le_rfl (by simpa using H.xB.le) ht
  have hk' : (row Y 0 t).k≤Y.alpha := (firstSlope H hx).trans hk
  have hx' := h t ht
  dsimp only at hx'
  rw [long_eq] at hx'
  exact ⟨hx'.1.imp_right (fun hh => .inr ⟨hk',(linked H true).rise_free H T hh⟩),
    hx'.2.imp_right (fun hh => .inr ⟨hk',hh.le⟩)⟩

lemma testedB (T : (Y.row false).Root) (hs : Y.s=0) (h : proofB Y) : tested Y 0 := by
  intro t ht
  have hx := between (Y:=Y) le_rfl (by simpa using H.xB.le) ht
  have hr : (row Y 0 t).Proper := proper H hx
  have hx' := h t ht
  dsimp only at hx'
  rw [long_eq] at hx'
  refine ⟨hx'.1.imp_right ?_,hx'.2.imp_right (case_cap hr)⟩
  rintro (hm|hm)
  · exact .inl ((linked H false).rise (q:=fun _ => 0) H T hs.symm (differentiableAt_const _) (.inl hs) hm)
  exact case_cap hr (.inr hm)

lemma testedA (hh : Y.x+Way.reachStep b≤Y.B) (h : proofA Y b) : tested Y (Way.reachStep b) := by
  intro t ht
  have hr : (row Y (Way.reachStep b) t).Proper :=
    proper H (between (Way.shift_pos b).le hh ht)
  exact ⟨(h t ht).1.imp_right (case_cap hr),(h t ht).2.imp_right (case_cap hr)⟩
end Slide

end PL01.Family.TwoQuery.Slate.Motion
