import Papers.ElmRaw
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

lemma J2 : j₂ Y.b Y.l Y.beta=Y.J2 := by
  rw [j₂,Pattern.gap,H.rightN.2.2.2,Data.J2,Data.post,delta,ang,len]
  ring
lemma J0 : j₀ Y.o Y.w Y.tau Y.t Y.b Y.l Y.beta=Y.J0 := by
  rw [j₀,H.rightA.2.2.2,H.rightN.2.1,show Pattern.gap Y.b Y.l Y.beta=Y.J2 from H.J2,
    Data.J0,Data.next,delta,ang,moment1,len,len,len]
  ring
lemma step (off : Bool) :
    (Y.row off).d=(Y.row off).S-(Y.row off).x+(Y.row off).J₀/(Y.row off).a := by
  change Y.d=Y.S-Y.x+j₀ Y.o Y.w Y.tau Y.t Y.b Y.l Y.beta/Y.e^2
  rw [H.J0,Data.d,sq]
lemma offer (off : Bool) : (Y.row off).q=(Y.row off).r2/2-(Y.row off).J₂ := by
  change Y.q=Y.r2/2-j₂ Y.b Y.l Y.beta
  rw [H.J2,Data.q]
lemma cost₁ : Y.term181=f₂ Y.z Y.W Y.s Y.L Y.alpha := by
  rw [f₂,Pattern.gap,H.leftA.2.2.2,H.leftN.2.1,H.leftN.2.2.2,Data.term181,Data.head,Data.wide]
  simp only [delta,ang,len,moment1]
  ring
lemma margin_eq : Y.res1=Y.R2/2-Y.q-f₂ Y.z Y.W Y.s Y.L Y.alpha := by
  rw [Data.res1,H.cost₁,Data.q,Data.R2]
  ring
lemma zero_eq : Y.res0=Y.S-Y.d*Y.x-Y.B-f₀ Y.x Y.L Y.alpha/Y.e^2 := by
  rw [f₀,Pattern.gap,H.leftN.2.2.2,Data.res0,Data.wide,delta,ang,len]
  ring

lemma contact (hz : Y.res0=0) (hh : 0≤Y.res1) (hs : Y.s=0 ∨ Y.res1=0) :
    (Y.row false).Contact := by
  refine ⟨H.offer _,H.step _,H.d,H.zero_eq.symm.trans hz,hh.trans_eq H.margin_eq,?_⟩
  rcases hs with h|h
  · left
    change Y.g false*Y.s=0
    rw [h,mul_zero]
  right
  exact sub_eq_zero.mp (H.margin_eq.symm.trans h)
end Alpha.Data.Good

end PL01.Family.TwoQuery.Slate
