import Papers.YarrowOpen
open Set Filter Metric Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
open PL01.Family.TwoQuery.Pattern
namespace Boundary
variable {v h k b z c l r x y s t u : ℝ}
namespace OpenSide
open Alpha
variable {Y : Alpha.Data} (H : OpenSide Y)
include H
lemma rightA : m₀ Y.w Y.tau Y.t=moment0 Y.w Y.tau Y.t ∧
    m₁ Y.w Y.tau Y.t=moment1 Y.w Y.tau Y.t ∧
    m₂ Y.w Y.tau Y.t=moment2 Y.w Y.tau Y.t ∧
    sag Y.w Y.tau Y.t=delta Y.w Y.tau Y.t :=
  compressed H.w H.tau.le H.t.le
lemma rightN : m₀ Y.b Y.l Y.beta=moment0 Y.b Y.l Y.beta ∧
    m₁ Y.b Y.l Y.beta=moment1 Y.b Y.l Y.beta ∧
    m₂ Y.b Y.l Y.beta=moment2 Y.b Y.l Y.beta ∧
    sag Y.b Y.l Y.beta=delta Y.b Y.l Y.beta :=
  compressed H.b_pos H.l0.le H.beta.le
lemma J2 : j₂ Y.b Y.l Y.beta=Y.J2 := by
  rw [j₂,Pattern.gap,H.rightN.2.2.2,Data.J2,Data.post,delta,ang,len]
  ring
lemma J0 : j₀ Y.o Y.w Y.tau Y.t Y.b Y.l Y.beta=Y.J0 := by
  rw [j₀,H.rightA.2.2.2,H.rightN.2.1,show Pattern.gap Y.b Y.l Y.beta=Y.J2 from H.J2,
    Data.J0,Data.next,delta,ang,moment1,len,len,len]
  ring
lemma mYY₁ (off : Bool) : (Y.row off).yy₁=Y.γ*Y.term235 := by
  change Ryy Y.γ Y.x Y.y Y.b Y.w Y.t Y.tau Y.l Y.beta=_
  rw [Ryy,quad,quad,H.rightA.1,H.rightA.2.1,H.rightA.2.2.1,
    H.rightN.1,H.rightN.2.1,H.rightN.2.2.1]
  simp only [Data.term235,Data.term230,Data.term220,Data.next,Data.post,moment2,moment0,
    moment1,ang,len]
  rw [← H.b2]
  ring
lemma mZZ₁ (off : Bool) : (Y.row off).zz₁=Y.γ*Y.term239/Y.C := by
  change Rzz Y.γ Y.z Y.b Y.w Y.t Y.tau Y.l Y.beta=_
  rw [Rzz,H.rightA.2.2.1,H.rightN.1,H.z2]
  simp only [Data.term239,Data.next,Data.post,moment2,moment0,ang,len]
  ring
lemma mRy : Ry Y.x Y.y Y.b Y.w Y.t Y.tau Y.l Y.beta=
    (Y.y/Y.B)*(moment1 Y.w Y.tau Y.t+moment1 Y.b Y.l Y.beta)-Y.x/Y.b*Y.term247 := by
  rw [Ry,H.rightA.2.1,H.rightN.2.1,H.rightA.1,H.rightN.1,H.b2]
  simp only [Data.term247,Data.next,Data.post,moment0,ang,len]
  ring
lemma shortYY : (Y.row true).yy₀+(Y.row true).yy₁-2*Y.e^2*Y.y^2=Y.G.res3 := by
  rw [Y.gyy,H.mYY₁]
  change _=0+Y.γ*Y.term235-Y.y*(Y.y*(Y.e*Y.e*2))
  ring
lemma shortZZ : (Y.row true).zz₀+(Y.row true).zz₁-Y.e^2*Y.C*Y.inv true=Y.G.res4 := by
  rw [Y.gzz,H.mZZ₁]
  change _=0+Y.γ*Y.term239/Y.C-(Y.γ/Y.C)*(Y.C*(Y.e*Y.e))
  simp [Data.inv,Data.g]
  ring
lemma shortXY : (Y.row true).xy-Y.e^2*(Y.d+Y.x)=Y.G.res5 := by
  rw [Chart.xy,H.mYY₁]
  have hl : Lyx (Y.row true).g (Y.row true).s (Y.row true).L (Y.row true).W
      (Y.row true).α (Y.row true).z=0 := by simp [Lyx,Data.row,Data.g]
  rw [hl]
  change (0+Y.x*(Y.γ*Y.term235)/Y.y^2+Y.x*Ry Y.x Y.y Y.b Y.w Y.t Y.tau Y.l Y.beta/Y.y)-_=
    0+Y.x*(Y.γ*Y.term235)/(Y.y*Y.y)+Y.x*(Y.y/Y.B*((1/2)*(1/(Y.t*Y.t+1/(Y.w*Y.w))-
    1/(1/(Y.w*Y.w)+Y.tau*Y.tau))+(1/2)*(1/(Y.beta*Y.beta+1/(Y.b*Y.b))-
    1/(1/(Y.b*Y.b)+Y.l*Y.l)))-Y.x/Y.b*Y.term247)/Y.y-(Y.e*Y.e)*(Y.x+Y.d)
  rw [H.mRy]
  simp only [moment1,len]
  ring
end OpenSide

end PL01.Family.TwoQuery.Slate.Boundary
