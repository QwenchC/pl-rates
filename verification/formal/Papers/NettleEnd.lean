import Papers.NettleTests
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

def Enough (Y : Alpha.Data) (x : ℝ) :=
  bill Y.z (Pattern.width (node Y x).k) (Y.row false).R≤Y.R2/2-Y.q

lemma passed (T : (Y.row off).Root) (hs : 0≤ s) (hu : Y.x+s≤Y.B)
    (hc : Enough Y (Y.x+s)) (hh : tested Y s) :
    Through (Y.row off) (path Y s) (act Y s) 1 := by
  apply via_trim (X:=Y.row off) (F:=path Y s) zero_le_one
  intro t ht
  have hx := between hs hu ht
  have he := valid H hx
  have hb : bill Y.z (Pattern.width (node Y (move Y s t)).k) (Y.row false).R≤Y.R2/2-Y.q :=
    (forward H ⟨le_add_of_nonneg_right hs,hu⟩ hx (interval hs hu ht).1 false).trans hc
  have hm := payment H T hx (hh t ht)
  have hf := he.first_cap (X:=Y.row off) hb hm
  exact ⟨flow _ _ _,he,he.available T hx.2 H.t.le (H.l.trans_eq (fixed_length H _).symm)
    (price H _ _) hf⟩

lemma finish (T : (Y.row off).Root) (s : ℝ) (hh : tested Y s) :
    Docked (Y.row off).a (Y.row off).R Y.z (Y.row off).terminalRadius (1+act Y s 1) := by
  have he := hh 1 (right_mem_Icc.mpr zero_le_one)
  rw [row,last] at he
  have hx := right_mem_Icc.mpr H.xB.le
  have h₁ := valid H hx
  have hr : (node Y Y.B).r≤(Y.row off).R := by
    apply (sq_le_sq₀ h₁.r.le (Sample.Proper.rpos (Y:=Y) off).le).mp
    rw [h₁.r2,radius,T.Rsq]
    change Y.r2≤Y.R2
    rw [show Y.R2=Y.r2+2*Y.e^2*Y.S from T.total]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg two_pos.le (sq_nonneg _)) H.S.le)
  rw [act,path,last]
  exact h₁.dock T rfl H.t.le (H.l.trans_eq (fixed_length H _).symm) hr
    (price H _ off) (payment H T hx he)

theorem end_reached (T : (Y.row off).Root) (hs : 0≤ s) (hu : Y.x+s≤Y.B)
    (hc : Enough Y (Y.x+s)) (hh : tested Y s) :
    tail (Y.row off) (act Y s 0) :=
  (passed H T hs hu hc hh).finish T (finish H T s hh)
end Slide

end PL01.Family.TwoQuery.Slate.Motion
