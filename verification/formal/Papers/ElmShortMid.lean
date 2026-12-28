import Papers.ElmActiveMid
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
namespace Alpha.Data
variable (Y : Data)

def G : Gamma.Data := ⟨Y.e,Y.v⟩
def Bmode : Beta.Data := ⟨Y.e,Y.v⟩
lemma gyy : (Y.row true).yy₀=0 := by simp [Chart.yy₀,Lyy,row,g]
lemma gzz : (Y.row true).zz₀=0 := by simp [Chart.zz₀,Lzz,row,g]
lemma rebate_eq : Y.G.rebate=Y.res1-Y.z*refund Y.W Y.R := by
  change Y.res1-Y.z*((Y.W-Y.R)*(5/3)-(Y.W*(Y.W*Y.W)-Y.R*(Y.R*Y.R))/(Y.W*(Y.W*2)))=_
  unfold refund
  ring
lemma shortQ : ((Y.row true).a+(Y.row true).R2)*(Y.row true).qU-
    (2*(Y.row true).q-(Y.row true).a*(Y.row true).C)*(Y.row true).inv=Y.G.res2 := by
  change _=(1-Y.x)*(Y.e*Y.e+Y.R2)-(Y.γ/Y.C)*(Y.r2-2*Y.J2-Y.C*(Y.e*Y.e))
  simp [row,qU,q,inv,g]
  ring
end Alpha.Data
namespace Alpha.Data.Good
variable {Y : Data} (H : Y.Good)
include H

lemma shortYY : (Y.row true).yy₀+(Y.row true).yy₁-2*Y.e^2*Y.y^2=Y.G.res3 := by
  rw [Y.gyy,H.mYY₁]
  change _=0+Y.γ*Y.term235-Y.y*(Y.y*(Y.e*Y.e*2))
  ring
lemma shortZZ : (Y.row true).zz₀+(Y.row true).zz₁-Y.e^2*Y.C*Y.inv true=Y.G.res4 := by
  rw [Y.gzz,H.mZZ₁]
  change _=0+Y.γ*Y.term239/Y.C-(Y.γ/Y.C)*(Y.C*(Y.e*Y.e))
  simp [inv,g]
  ring
lemma shortXY : (Y.row true).xy-Y.e^2*(Y.d+Y.x)=Y.G.res5 := by
  rw [Chart.xy,H.mYY₁]
  have hl : Lyx (Y.row true).g (Y.row true).s (Y.row true).L (Y.row true).W
      (Y.row true).α (Y.row true).z=0 := by simp [Lyx,row,g]
  rw [hl]
  change (0+Y.x*(Y.γ*Y.term235)/Y.y^2+Y.x*Ry Y.x Y.y Y.b Y.w Y.t Y.tau Y.l Y.beta/Y.y)-_=
    0+Y.x*(Y.γ*Y.term235)/(Y.y*Y.y)+Y.x*(Y.y/Y.B*((1/2)*(1/(Y.t*Y.t+1/(Y.w*Y.w))-
    1/(1/(Y.w*Y.w)+Y.tau*Y.tau))+(1/2)*(1/(Y.beta*Y.beta+1/(Y.b*Y.b))-
    1/(1/(Y.b*Y.b)+Y.l*Y.l)))-Y.x/Y.b*Y.term247)/Y.y-(Y.e*Y.e)*(Y.x+Y.d)
  rw [H.mRy]
  simp only [moment1,len]
  ring
lemma eqs_short (h₂ : Y.G.res2=0) (h₃ : Y.G.res3=0) (h₄ : Y.G.res4=0)
    (h₅ : Y.G.res5=0) : (Y.row true).Equations :=
  ⟨sub_eq_zero.mp (Y.shortQ.trans h₂),sub_eq_zero.mp (H.shortYY.trans h₃),
    sub_eq_zero.mp (H.shortZZ.trans h₄),sub_eq_zero.mp (H.shortXY.trans h₅)⟩
lemma short (hm : Y.G.res0=0) (hs : Y.s=0) (hk : Y.k≤Y.alpha) (hr : 0≤Y.G.rebate)
    (h₂ : Y.G.res2=0) (h₃ : Y.G.res3=0) (h₄ : Y.G.res4=0) (h₅ : Y.G.res5=0) :
    (Y.row true).Root := by
  rw [Y.rebate_eq] at hr
  refine ⟨H.frame _,H.leave_short hk,H.mass _,?_,H.eqs_short h₂ h₃ h₄ h₅⟩
  refine ⟨H.offer _,H.step _,H.d,?_,H.reimburse hs hk (sub_nonneg.mp hr),Or.inl (zero_mul _)⟩
  change Y.S-Y.x*Y.d-Y.B=0 at hm
  change Y.S-Y.d*Y.x-Y.B-f₀ Y.x Y.alpha Y.alpha/Y.e^2=0
  rw [f₀,gap_same,mul_zero,zero_div,sub_zero,mul_comm Y.d,hm]
end Alpha.Data.Good

end PL01.Family.TwoQuery.Slate
