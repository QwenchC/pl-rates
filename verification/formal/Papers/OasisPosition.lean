import Papers.OasisVectors
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {x : ℝ} {v : ℝ → Point Upper.cfg} {Y : Upper.Data}

namespace Chart.Frame
variable {Q : Chart} (H : Q.Frame)
include H
lemma drift : Q.D0-Q.D1=Q.a*Q.S := by
  rw [D0,D1,H.total];ring
lemma offer_of (h : Q.q=Q.V^2/2+Q.z*Q.P12) : Q.q=Q.r2/2-Q.J₂ := by
  rw [h,H.J₂_eq,D1];ring
lemma step_of (h : Q.a*(Q.d+Q.x)=Q.D0-Q.P10) : Q.d=Q.S-Q.x+Q.J₀/Q.a := by
  rw [H.J₀_eq]
  have ha := H.pos
  field_simp
  linarith [H.drift]
lemma merit_equation (K : Q.Leave) (h : Q.a*(Q.d+Q.x)=Q.D0-Q.P10) :
    Q.a*(Q.S-Q.d*Q.x-Q.B-Q.F₀/Q.a)=Q.y*(Q.P01-Q.P11-Q.a*Q.y) := by
  rw [H.F₀_eq K,mul_sub,mul_div_cancel₀ _ H.pos.ne',H.ellipse]
  linear_combination (norm:=ring) H.align-H.drift-Q.x*h
lemma contact_of (K : Q.Leave) (hd : 0<Q.d)
    (hq : Q.q=Q.V^2/2+Q.z*Q.P12)
    (h₀ : Q.a*(Q.d+Q.x)=Q.D0-Q.P10)
    (h₁ : Q.P01-Q.P11=Q.a*Q.y)
    (h₂ : Q.P02=Q.P12) : Q.Contact := by
  have hm := H.merit_equation K h₀
  rw [h₁,sub_self,mul_zero] at hm
  have hh : Q.R2/2-Q.q=Q.F₂ := by rw [H.F₂_eq K,hq,h₂,D0];ring
  exact ⟨H.offer_of hq,H.step_of h₀,hd,(mul_eq_zero.mp hm).resolve_left H.pos.ne',
    sub_nonneg.mpr hh.ge,.inr hh⟩
end Chart.Frame

namespace Upper.Data.Good
variable (H : Y.Good)
include H

lemma D1 : Y.row.D1=Y.e^2*Y.D := by
  rw [Chart.D1,H.entry_sq]
  change (Y.e^2*Y.r2-Y.e^4*Y.v2)/2=_
  rw [Data.D];ring
lemma n : Y.row.n=Y.e^2*Y.n := by
  rw [Chart.n,H.a1m0,H.c1m0,Data.n]
  have he := H.pos
  have hl := H.L1
  simp only [row]
  field_simp
lemma P10 : Y.row.P10=Y.e^2*Y.P10 := by
  rw [Chart.P10,H.D1,H.n,Data.P10]
  simp only [row]
  have he := H.pos
  have hb := H.B
  rw [x_eq]
  field_simp
lemma P11 : Y.row.P11=Y.e*Y.P11 := by
  rw [Chart.P11,H.D1,H.n,Data.P11]
  simp only [row]
  have he := H.pos
  have hb := H.B
  field_simp
lemma P12 : Y.row.P12=Y.e*Y.P12 := by
  rw [Chart.P12,H.a1m1,H.c1m0,Data.P12]
  simp only [row]
  have he := H.pos
  have hz := H.Z
  have hl := H.L1
  field_simp
lemma P01 : Y.row.P01-Y.row.P11=Y.row.a*Y.row.y := by
  rw [Chart.P01,H.a0m1,H.c0m0,H.P11]
  simp only [row]
  have he := H.pos
  have hl := H.L0
  have hh := H.e0
  rw [Data.eq0] at hh
  field_simp at hh ⊢
  linarith
end Upper.Data.Good

end PL01.Family.TwoQuery.Slate
