import Papers.ElmMatrixMid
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

omit H in
lemma eqQ : ((Y.row false).a+(Y.row false).R2)*(Y.row false).qU-
    (2*(Y.row false).q-(Y.row false).a*(Y.row false).C)*(Y.row false).inv=Y.res2 := by
  simp only [row,qU,q,inv,g,Data.γ,ite_false,Bool.false_eq_true,Data.res2]
  ring
lemma eqYY : (Y.row false).yy₀+(Y.row false).yy₁-2*Y.e^2*Y.y^2=Y.res3 := by
  rw [H.mYY₀,H.mYY₁,Data.res3,Data.γ];ring
lemma eqZZ : (Y.row false).zz₀+(Y.row false).zz₁-Y.e^2*Y.C*Y.inv false=Y.res4 := by
  rw [H.mZZ₀,H.mZZ₁,Data.res4]
  simp [inv,g,Data.γ]
  ring
lemma eqXY : (Y.row false).xy-Y.e^2*(Y.d+Y.x)=Y.res5 := by
  rw [Chart.xy,H.mYY₁]
  change (Lyx (Y.y/Y.k) Y.s Y.L Y.W Y.alpha Y.z+Y.x*(Y.γ*Y.term235)/Y.y^2+
    Y.x*Ry Y.x Y.y Y.b Y.w Y.t Y.tau Y.l Y.beta/Y.y)-_=_
  rw [H.mXY₀,H.mRy,Data.res5,Data.γ]
  simp only [moment1,len]
  ring

lemma eqs_full (h₂ : Y.res2=0) (h₃ : Y.res3=0) (h₄ : Y.res4=0) (h₅ : Y.res5=0) :
    (Y.row false).Equations :=
  ⟨sub_eq_zero.mp ((eqQ (Y:=Y)).trans h₂),sub_eq_zero.mp (H.eqYY.trans h₃),
    sub_eq_zero.mp (H.eqZZ.trans h₄),sub_eq_zero.mp (H.eqXY.trans h₅)⟩

lemma full (hz : Y.res0=0) (hh : 0≤Y.res1) (hs : Y.s=0 ∨ Y.res1=0)
    (hl : Y.alpha≤Y.L) (h₂ : Y.res2=0) (h₃ : Y.res3=0) (h₄ : Y.res4=0) (h₅ : Y.res5=0) :
    (Y.row false).Root :=
  ⟨H.frame _,H.leave_full hl,H.mass _,H.contact hz hh hs,H.eqs_full h₂ h₃ h₄ h₅⟩
end Alpha.Data.Good

end PL01.Family.TwoQuery.Slate
