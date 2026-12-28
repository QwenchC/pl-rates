import Papers.ElmRebateMid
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

lemma mYY₀ : (Y.row false).yy₀=(Y.y/Y.k)*Y.term204 := by
  change Lyy (Y.y/Y.k) Y.k Y.s Y.L Y.W Y.alpha Y.z=_
  rw [Lyy,H.leftA.2.2.1,H.leftN.1]
  simp only [Data.term204,Data.head,Data.wide,moment2,moment0,ang,len]
  ring
lemma mYY₁ (off : Bool) : (Y.row off).yy₁=Y.γ*Y.term235 := by
  change Ryy Y.γ Y.x Y.y Y.b Y.w Y.t Y.tau Y.l Y.beta=_
  rw [Ryy,quad,quad,H.rightA.1,H.rightA.2.1,H.rightA.2.2.1,
    H.rightN.1,H.rightN.2.1,H.rightN.2.2.1]
  simp only [Data.term235,Data.term230,Data.term220,Data.next,Data.post,moment2,moment0,
    moment1,ang,len]
  rw [← H.b2]
  ring
lemma mZZ₀ : (Y.row false).zz₀=(Y.y/Y.k)*Y.term209 := by
  change Lzz (Y.y/Y.k) Y.s Y.L Y.W Y.alpha Y.z=_
  rw [Lzz,H.leftA.1,H.leftN.1]
  simp only [Data.term209,Data.head,Data.wide,moment0,ang,len]
  ring
lemma mZZ₁ (off : Bool) : (Y.row off).zz₁=Y.γ*Y.term239/Y.C := by
  change Rzz Y.γ Y.z Y.b Y.w Y.t Y.tau Y.l Y.beta=_
  rw [Rzz,H.rightA.2.2.1,H.rightN.1,H.z2]
  simp only [Data.term239,Data.next,Data.post,moment2,moment0,ang,len]
  ring
lemma mXY₀ : Lyx (Y.y/Y.k) Y.s Y.L Y.W Y.alpha Y.z=Y.term251 := by
  rw [Lyx,ite_eq_right (div_pos H.y H.k).ne',H.leftA.2.2.1,H.leftN.2.1]
  simp only [Data.term251,Data.head,moment2,moment1,moment0,ang,len]
  ring
lemma mRy : Ry Y.x Y.y Y.b Y.w Y.t Y.tau Y.l Y.beta=
    (Y.y/Y.B)*(moment1 Y.w Y.tau Y.t+moment1 Y.b Y.l Y.beta)-Y.x/Y.b*Y.term247 := by
  rw [Ry,H.rightA.2.1,H.rightN.2.1,H.rightA.1,H.rightN.1,H.b2]
  simp only [Data.term247,Data.next,Data.post,moment0,ang,len]
  ring
end Alpha.Data.Good

end PL01.Family.TwoQuery.Slate
