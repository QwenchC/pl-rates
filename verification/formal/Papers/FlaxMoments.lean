import Papers.FlaxShape
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {s : ℝ} {V : ℝ → Point Delta.cfg} {Y : Delta.Data}
namespace Delta.Data.Good
variable (H : Y.Good)
include H

lemma arrive : Pattern.reach Y.w Y.t^2=Y.r2 := by
  rw [reach_sq H.w,H.winv,Y.r_eq]
lemma enter : Pattern.reach Y.w Y.tau^2=Y.V2 := by
  rw [reach_sq H.w,H.w2]
  change 1/(1/Y.w2+Y.tau^2)=1/(1/Y.w2+Y.tau*Y.tau)
  rw [sq]
lemma stop : Pattern.reach Y.W Y.Kr^2=Y.R2 := by
  rw [reach_sq H.W,Y.W_inv,H.kr_sq,add_sub_cancel,one_div_one_div]
lemma p_t : Y.z0=zig Y.w Y.D Y.tau Y.t := by
  rw [zig,H.w2]
  change Y.D*Y.w/(1+Y.t*(Y.tau*Y.w2))=_
  ring_nf

lemma m1 : m₁ Y.w Y.tau Y.t=Y.e*Y.m1 := by
  rw [diff_scaled H.w (slide (Y:=Y)),H.arrive,H.enter,Data.m1]
  ring
omit H in
lemma p_k : Y.zK=zig Y.W Y.gapK (1/Y.z) Y.Kr := by
  rw [Data.zK,zig]
  ring_nf
end Delta.Data.Good
namespace Delta.Data.Solved
variable (H : Y.Solved)
include H

lemma area : Pattern.angle Y.w Y.tau Y.t=Y.e*Y.angle := by
  rw [angle_scaled H.w H.tau.le H.t.le (Good.slide (Y:=Y)) H.p_t H.small_A,Y.totalA]
lemma sagA : sag Y.w Y.tau Y.t=Y.e^2*Y.I := by
  rw [sag_scaled H.w H.tau.le H.t.le (Good.slide (Y:=Y)) H.p_t H.small_A,H.arrive,Y.totalI]
lemma m0 : m₀ Y.w Y.tau Y.t=Y.e*Y.m0 := by
  have h := sag_eq Y.w Y.tau Y.t
  rw [H.sagA,H.m1] at h
  rw [Data.m0]
  linarith
lemma m2 : m₂ Y.w Y.tau Y.t=Y.e*Y.m2 := by
  rw [m₂,H.area,H.m0,H.w2]
  change _=Y.e*(Y.w2*(Y.angle-Y.m0))
  ring
lemma sagK : Y.z*sag Y.W (1/Y.z) Y.Kr=Y.e^2*Y.Fr := by
  rw [sag_scaled H.W (one_div_pos.mpr H.z).le H.kr.le H.cap_gap (Good.p_k (Y:=Y)) H.small_K,
    H.stop,Y.totalRf]
  ring
end Delta.Data.Solved

end PL01.Family.TwoQuery.Slate
