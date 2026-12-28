import Papers.NettleElbow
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

theorem alpha_end (T : (Y.row false).Root) (h : Way.vary Y (Way.shoulder b)) (hp : proofA Y b) :
    tail (Y.row false) Y.d := by
  obtain ⟨a,hp₀,hp₁⟩ := h
  have hh := Way.vary_safe H T rfl hp₀ hp₁
  have h₁ := right_mem_Icc.mpr (zero_le_one : (0:ℝ)≤1)
  have he := hp₁ 1 h₁
  have h₂ := (hh 1 h₁).2
  obtain ⟨hu,hs⟩ := Way.terminal he
  have h₃ : Y.alpha<((Way.shoulder b).row Y 1).k := by
    have hk : 0<((Way.shoulder b).row Y 1).k-Raw.alpha Y :=
      he.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [Raw.alpha_eq] at hk
    exact sub_pos.mp hk
  have hc := end_bill H h₂ hs h₃
  have hj := end_reached H T (Way.shift_pos b).le hu.le hc (testedA H hu.le hp)
  have ht := (Way.thru H T hh).line_of T
  rw [Way.zero _ H T,end_act H h₂] at ht
  exact tail.connect ht hj
end Slide

end PL01.Family.TwoQuery.Slate.Motion
