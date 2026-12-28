import Papers.FlaxZero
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

lemma equations_zero (he : Y.e=0) :
    Y.X*Y.m1=Y.C^2 ∧ Y.X*Y.m1=2*Y.B^2 ∧ Y.d=Y.X*(Y.m1/Y.B) ∧
    Y.I=Y.d-Y.B ∧ 1+2*Y.B+Y.C=Y.D*Y.X*Y.r2 := by
  obtain ⟨hx,hy,ho,hτ,ht,hS,hR,hv⟩ := H.origin he
  obtain ⟨hm,hz,h₂,hi⟩ := H.m_origin he
  have h₀ := H.eq0
  have h₁ := H.eq1
  have h3 := H.eq2
  have h4 := H.eq3
  have h5 := H.eq4
  rw [Data.res0,hx,hS,ho] at h₀
  rw [Data.res1,hx,hS,ho,he] at h₁
  rw [Data.res2,hx,h₂,ho] at h3
  rw [Data.res3,hx,ho,h₂,hy] at h4
  rw [Data.res4,hx] at h5
  have hb := H.B
  refine ⟨by linarith,?_,?_,by linarith,by linarith⟩
  · simp only [zero_mul,zero_div,mul_zero,one_mul,mul_one,add_zero,sub_zero] at h4
    field_simp at h4
    nlinarith [H.b2,mul_pos H.b H.b]
  simp only [zero_mul,zero_div,sub_zero] at h5
  linarith
lemma main_zero (he : Y.e=0) :
    Y.d=2*Y.B ∧ Y.I=Y.B ∧ Y.C=1 ∧ Y.mon=0 ∧ Y.sep=0 := by
  obtain ⟨hx,hy,ho,hτ,ht,hS,hR,hv⟩ := H.origin he
  obtain ⟨hm,hz,h₂,hi⟩ := H.m_origin he
  obtain ⟨hc,hm',hd,hI,hh⟩ := H.equations_zero he
  have hb := H.B
  have hC := H.C
  have hr := H.r_pos
  have hd' : Y.d=2*Y.B := by
    rw [hd,← mul_div_assoc,hm'];field_simp
  have ha : Y.D*Y.X*Y.r2=Y.X*Y.m1*(1/Y.B+1/Y.C+1) := by
    have hep : 1/Y.B+1/Y.C+1=1/Y.r2 := by rw [Y.r_eq,ht,one_div_one_div,one_pow]
    rw [hep,hm];field_simp
  rw [ha,mul_add,mul_add,hm',show 2*Y.B^2=Y.C^2 from hm'.symm.trans hc] at hh
  have h₁ : Y.C^2*(1/Y.B)=2*Y.B := by rw [← hc,hm'];field_simp
  have h₃ : Y.C^2*(1/Y.C)=Y.C := by field_simp
  rw [h₁,h₃] at hh
  have heC : Y.C=1 := by nlinarith
  refine ⟨hd',by linarith,heC,?_,?_⟩
  · rw [Data.mon,hS,Data.c,hx,hd'];ring
  rw [Data.sep,h₂,hx,ho,heC]
  simp [← hd]
end Delta.Data.Base

end PL01.Family.TwoQuery.Slate
