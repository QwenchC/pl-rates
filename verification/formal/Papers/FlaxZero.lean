import Papers.FlaxData
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {s : ℝ} {V : ℝ → Point Delta.cfg} {Y : Delta.Data}
namespace Delta.Data.Base
variable (H : Y.Base)
include H

lemma origin (he : Y.e=0) :
    Y.x=0 ∧ Y.y=Y.b ∧ Y.o=1 ∧ Y.tau=1 ∧ Y.t=1 ∧ Y.S=Y.B ∧
    Y.R2=Y.r2 ∧ Y.V2=Y.r2 := by
  have hx : Y.x=0 := by simp [Data.x,he]
  have hy : Y.y=Y.b := by simp [Data.y,hx,Data.b]
  have ho : Y.o=1 := by rw [Data.o,hy,div_self H.b.ne']
  have hτ : Y.tau=1 := by simp [Data.tau,hx,ho]
  have ht : Y.t=1 := by simp [Data.t,hτ,he]
  exact ⟨hx,hy,ho,hτ,ht,by simp [Data.S,hx],by simp [Data.R2,he],
    by rw [Data.V2,Data.r2,hτ,ht]⟩
lemma z0_origin (he : Y.e=0) : Y.w*Y.z0=Y.D*Y.r2 := by
  obtain ⟨_,_,_,hτ,ht,_⟩ := H.origin he
  have hw := H.w
  change Y.w*(Y.D*Y.w/(1+Y.t*(Y.tau*Y.w2)))=Y.D*(1/(1/Y.w2+Y.t*Y.t))
  rw [hτ,ht,← H.w2]
  field_simp
lemma m_origin (he : Y.e=0) :
    Y.m1=Y.D*Y.r2^2 ∧ Y.m0=Y.m1 ∧ Y.m2=Y.m1 ∧ Y.I=Y.D*Y.m1/2 := by
  obtain ⟨hx,hy,ho,hτ,ht,hS,hR,hv⟩ := H.origin he
  have hm : Y.m1=Y.D*Y.r2^2 := by rw [Data.m1,hv,hτ,ht];ring
  have hz : Y.m0=Y.m1 := by simp [Data.m0,hτ,he]
  have hi : Y.I=Y.D*Y.m1/2 := by
    rw [Data.I,hm,he,ht]
    linear_combination (norm:=ring) (Y.D*Y.r2/2)*H.z0_origin he
  refine ⟨hm,hz,?_,hi⟩
  have ha : Y.angle=Y.D*Y.r2 := by simp [Data.angle,he,H.z0_origin he]
  change Y.w2*(Y.angle-Y.m0)=Y.m1
  rw [ha,hz,hm]
  change Y.w2*(Y.D*(1/(1/Y.w2+Y.t*Y.t))-Y.D*(1/(1/Y.w2+Y.t*Y.t))^2)=_
  rw [Data.r2,ht]
  change Y.w2*(Y.D*(1/(1/Y.w2+1*1))-Y.D*(1/(1/Y.w2+1*1))^2)=Y.D*(1/(1/Y.w2+1*1))^2
  have hw := H.w2pos
  field_simp
  ring
end Delta.Data.Base

end PL01.Family.TwoQuery.Slate
