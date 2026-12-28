import Papers.TansyOut
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {X Y : Chart} {p e s t w x y : ℝ} {F : ℝ → Chart}

namespace Alpha.Data.Good
variable {Z : Data} (H : Z.Good)
include H
lemma paired (off : Bool) : (Z.row off).pairCoeff=Z.term299 := by
  change m₂ Z.w Z.tau Z.t/Z.B-Z.x/(Z.b*Z.y)*m₁ Z.w Z.tau Z.t=_
  rw [H.rightA.2.2.1,H.rightA.2.1]
  simp only [Data.term299,Data.next,moment2,moment0,moment1,len,ang]
  ring_nf
lemma tail_coeff (off : Bool) : (Z.row off).tailCoeff=Z.term307 := by
  rw [Chart.tailCoeff,H.paired]
  change Z.t*Z.term299+m₁ Z.b Z.l Z.beta/Z.B-
    Z.x*Z.t/(Z.b*Z.y*Z.l)*m₀ Z.b Z.l Z.beta=_
  rw [H.rightN.2.1,H.rightN.1]
  simp only [Data.term307,Data.post,moment0,moment1,len,ang]
  ring_nf
lemma base_n (off : Bool) : (Z.row off).n=Z.term247 := by
  change m₀ Z.w Z.tau Z.t+Z.t/Z.l*m₀ Z.b Z.l Z.beta=_
  rw [H.rightA.1,H.rightN.1]
  simp only [Data.term247,Data.post,Data.next,moment0,len,ang]
  ring_nf
lemma short_gap :
    (Z.row true).separation=Z.d-(Z.γ/Z.C*Z.term307)/(Z.e*Z.e*(Z.γ/Z.C)) := by
  rw [Chart.separation,H.tail_coeff]
  change Z.d-(Z.γ/Z.C*Z.term307+0*Z.κ/Z.z*(Z.row true).component)/
    (Z.e^2*(0*Z.s/Z.z+Z.γ/Z.C))=_
  rw [zero_mul,zero_mul,zero_div,zero_mul,zero_add,add_zero,sq]
lemma separation : (Z.row false).separation=Z.sep := by
  rw [Chart.separation,H.tail_coeff,Chart.component,H.base_n]
  change Z.d-(Z.γ/Z.C*Z.term307+Z.y/Z.k*Z.s/Z.z*((m₁ Z.w Z.tau Z.t+
    m₁ Z.b Z.l Z.beta)/Z.B-Z.x/(Z.b*Z.y)*Z.term247))/
    (Z.e^2*(Z.y/Z.k*Z.s/Z.z+Z.γ/Z.C))=_
  rw [H.rightA.2.1,H.rightN.2.1]
  simp only [moment1,len,Data.γ,Data.sep,Data.term312]
  ring_nf
end Alpha.Data.Good

end PL01.Family.TwoQuery.Slate
