import Papers.FlaxEcho
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
namespace Echo
variable {Q : Chart} {Z : Alpha.Data} (H : Echo Q Z)
include H

lemma spread : Q.o^2-(Q.x*Q.β)^2=(Q.x*Q.β/(Q.z*Q.t))^2 := by
  have hl := H.good.single
  rw [← H.good.z2] at hl
  have h : (Q.x*Q.l*Q.β)^2=(Q.t*Q.o)^2 := by rw [H.boundary]
  rw [mul_pow,mul_pow,mul_pow,hl] at h
  have hz := H.good.height
  have ht := H.good.tap
  field_simp at h ⊢
  linear_combination (norm:=ring) -h
lemma t : Z.t=Q.t := by
  have hz := H.good.height
  have ht := H.good.tap
  have hx := H.good.x0
  have hb := H.good.beta
  rw [Alpha.Data.t,H.o,H.x,H.beta,H.z,← sq,← sq,H.spread,
    Real.sqrt_sq (by positivity)]
  field_simp
lemma l : Z.l=Q.l := by
  rw [Alpha.Data.l,H.t,H.C,← sq,add_comm,← H.good.single,Real.sqrt_sq H.good.last.le]
lemma gamma : Z.γ=Q.γ := by rw [Alpha.Data.γ,H.x,H.o,H.t,H.good.second]
lemma J2 : Z.J2=Q.J₂ := by
  have he := (compressed H.good.base H.good.last.le H.good.beta.le).2.2.2
  rw [Chart.J₂,j₂,Pattern.gap,he,Alpha.Data.J2,Alpha.Data.post,H.b,H.beta,H.l,delta,ang,len]
  ring
lemma J0 : Z.J0=Q.J₀ := by
  have he := (compressed H.good.pw (H.good.tap.trans H.good.before).le H.good.tap.le).2.2.2
  have hf := (compressed H.good.base H.good.last.le H.good.beta.le).2.1
  rw [Chart.J₀,j₀,he,hf,Alpha.Data.J0,H.J2,Alpha.Data.next,H.b,H.w,H.beta,H.l,H.o,H.t,
    H.tau,Chart.J₂,j₂]
  simp only [delta,ang,moment1,len]
  ring
lemma d : Z.d=Q.d := by
  rw [Alpha.Data.d,H.J0,H.S,H.x,← sq,H.a,H.good.step]
lemma q : Z.q=Q.q := by rw [Alpha.Data.q,H.J2,H.r2,H.good.offer]

lemma established (hS : 0<Q.S) (hs : 0≤Z.s) (hu : Z.s<1/Q.z) : Z.Good := by
  constructor
  · exact H.e
  · rw [H.x];exact H.good.x0
  · rw [H.x,H.B];exact H.good.xB
  · rw [H.B];exact H.good.B1
  · rw [H.C];exact H.good.Cpos
  · rwa [H.S]
  · rw [H.alpha];exact H.good.alpha
  · rw [H.beta];exact H.good.beta
  · rw [H.t];exact H.good.tap
  · rw [H.t,H.tau];exact H.good.before
  · rw [H.l,H.beta];exact H.good.order
  · exact hs
  · rwa [H.z]
  rw [H.d];exact H.good.positive
end Echo

end PL01.Family.TwoQuery.Slate
