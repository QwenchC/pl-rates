import Papers.YarrowReversed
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

lemma price : (project (Y.row true)).mass Y.t=Y.inv true := by
  rw [Key.mass_eq]
  change Y.o^2+Y.x*Y.o/Y.t*(1/Y.z^2-lengthT Y.z Y.t*Y.beta)=
    0*Y.s/Y.z+Y.γ/Y.C
  rw [H.length,H.z2,← H.jump_clear,Data.γ]
  ring
lemma step : (project (Y.row true)).step Y.t=Y.d := by
  rw [Key.step_eq _ H.z_pos]
  change Y.S-Y.x+j₀ Y.o Y.w Y.tau Y.t Y.b (lengthT Y.z Y.t) Y.beta/Y.e^2=_
  rw [H.length,H.J0,sq];rfl
lemma offer : (project (Y.row true)).offer Y.t=Y.q := by
  rw [Key.price_eq]
  change Y.r2/2-j₂ Y.b (lengthT Y.z Y.t) Y.beta=_
  rw [H.length,H.J2];rfl
lemma yy : (project (Y.row true)).yy Y.t=(Y.row true).yy₁ := by
  rw [Key.yy_eq _ H.t H.z_pos]
  simp only [project,Chart.yy₁,Data.row,H.length,Data.γ]
lemma zz : (project (Y.row true)).zz Y.t=(Y.row true).zz₁ := by
  rw [Key.zz_eq _ H.t H.z_pos]
  simp only [project,Chart.zz₁,Data.row,H.length,Data.γ]
lemma ry : (project (Y.row true)).ry Y.t=Ry Y.x Y.y Y.b Y.w Y.t Y.tau Y.l Y.beta := by
  rw [Key.ry_eq]
  simp only [project,Data.row,H.length]

theorem formula (hs : Y.s=0) : Gamma.system.real Gamma.cfg.n Y.e Y.v=
    (project (Y.row true)).system Y.t := by
  funext i
  change Fin 6 at i
  change Expr.eval exactR _ (Gamma.system i.val)=_
  rw [← numeric_eq]
  fin_cases i
  · change Y.S-Y.x*Y.d-Y.B=(project (Y.row true)).eq₀ Y.t
    rw [Key.eq₀,H.step]
    change _=Y.S-Y.d*Y.x-Y.b^2
    rw [H.b2,mul_comm Y.x]
  · exact hs
  · change Y.G.res2=(project (Y.row true)).eq₂ Y.t
    rw [← Y.shortQ,Key.eq₂,H.price,H.offer]
    change _=(Y.e^2+Y.R2)*(1-Y.x)-(2*Y.q-Y.e^2*Y.z^2)*Y.inv true
    rw [H.z2];rfl
  · change Y.G.res3=(project (Y.row true)).eq₃ Y.t
    rw [← H.shortYY,Y.gyy,zero_add,Key.eq₃,H.yy];rfl
  · change Y.G.res4=(project (Y.row true)).eq₄ Y.t
    rw [← H.shortZZ,Y.gzz,zero_add,Key.eq₄,H.zz,H.price]
    change _=(Y.row true).zz₁-Y.e^2*Y.z^2*Y.inv true
    rw [H.z2]
  change Y.G.res5=(project (Y.row true)).eq₅ Y.t
  have hl : Lyx (Y.row true).g (Y.row true).s (Y.row true).L (Y.row true).W
      (Y.row true).α (Y.row true).z=0 := by simp [Lyx,Data.row,Data.g]
  rw [← H.shortXY,Chart.xy,hl,zero_add,Key.eq₅,H.yy,H.ry,H.step];rfl
end OpenSide

end PL01.Family.TwoQuery.Slate.Boundary
