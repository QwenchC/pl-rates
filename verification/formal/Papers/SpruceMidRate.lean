import Papers.SpruceMiddle
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Alpha.Data
def eastSum (Z : Data) :=
  Z.γ*(Z.t*ang Z.w Z.tau Z.t+Z.l*ang Z.b Z.l Z.beta)
def fullSum (Z : Data) :=
  Z.eastSum+Z.y/Z.k*(Z.s*ang Z.W (1/Z.z) Z.s+Z.L*ang 1 Z.L Z.alpha)

namespace Good
variable {Z : Data} (H : Z.Good)
include H
lemma offSum : (Z.row true).duration=Z.eastSum := by
  change 0*_+Z.γ*(Z.t*Pattern.angle Z.w Z.tau Z.t+
    Z.l*Pattern.angle Z.b Z.l Z.beta)=_
  rw [zero_mul,zero_add,angle_single H.w (H.t.trans H.tau).le H.t.le,
    angle_single H.b H.l0.le H.beta.le];rfl

lemma onSum : (Z.row false).duration=Z.fullSum := by
  change Z.y/Z.k*(Z.s*Pattern.angle Z.W (1/Z.z) Z.s+Z.L*Pattern.angle 1 Z.L Z.alpha)+
    Z.γ*(Z.t*Pattern.angle Z.w Z.tau Z.t+Z.l*Pattern.angle Z.b Z.l Z.beta)=_
  rw [angle_single H.w (H.t.trans H.tau).le H.t.le,angle_single H.b H.l0.le H.beta.le,
    angle_single H.W (one_div_pos.mpr H.z).le H.s,
    angle_single one_pos H.L0.le H.alpha.le,add_comm];rfl

lemma full_rate : (Z.row false).decay=Z.rate := by
  rw [Chart.decay,H.onSum]
  have he : Z.fullSum=Z.term285 := by
    unfold fullSum eastSum ang Data.γ
    rfl
  rw [he]
  change (1+Z.e^2)^2*Z.term285/(Z.e^2*(Z.e^2+Z.R2)*(Z.y/Z.k*Z.s/Z.z+Z.γ/Z.C))=_
  rw [Data.rate,Data.γ];ring_nf

lemma short_rate : (Z.row true).decay=
    Z.eastSum*((Z.e*Z.e+1)*(Z.e*Z.e+1))/(Z.γ/Z.C*(Z.e*Z.e*(Z.e*Z.e+Z.R2))) := by
  rw [Chart.decay,H.offSum]
  change (1+Z.e^2)^2*Z.eastSum/(Z.e^2*(Z.e^2+Z.R2)*(0*Z.s/Z.z+Z.γ/Z.C))=_
  rw [zero_mul,zero_div,zero_add];ring_nf
end Good
end Alpha.Data

lemma Gamma.gross (he : e∈Icc Delta.mark Gamma.mark) : (Gamma.shape e).decay=Gamma.readrate e := by
  have hd := Gamma.domain he
  exact ((Gamma.regular hd).good (by linarith [hd.1]) (JoinThree.crosses.after hd he.1)).short_rate
lemma Beta.gross (he : e∈Icc Gamma.mark Beta.mark) : (Beta.shape e).decay=Beta.readrate e := by
  have hd := Beta.domain he
  exact ((Beta.regular hd).good (by linarith [hd.1])).full_rate
lemma Alpha.gross (he : e∈Icc Beta.mark 1) : (Alpha.shape e).decay=Alpha.readrate e := by
  have hd := Alpha.domain he
  exact ((Alpha.regular hd).good (by linarith [hd.1]) (JoinOne.crosses.after hd he.1)).full_rate

end PL01.Family.TwoQuery.Slate
