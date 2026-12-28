import Papers.TansyAtZero
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
namespace Upper.Start
open Data

lemma J11_eq : Z.J11=Z.c*Z.B := by
  have hb := B
  rw [Data.J11,g_eq,k_eq,L0_eq,c0,e]
  field_simp
  ring
lemma J22_eq : Z.J22=0 := by simp [Data.J22,e]
lemma H11_eq : Z.H11=Z.c*Z.B/Z.K := by
  have hb := B
  have hz := zpos
  have hk := K
  rw [Data.H11,gam_eq,c12,L1_eq,y_eq,e]
  simp only [zero_mul,mul_zero,zero_add,add_zero,zero_div]
  field_simp
lemma H22_eq : Z.H22=Z.c*Z.B/Z.K := by
  have hb := B
  have hz := zpos
  have hk := K
  rw [Data.H22,gam_eq,c1,L1_eq,e]
  simp only [zero_mul,mul_zero,zero_add,add_zero]
  field_simp

lemma coordinates : Z.B=Z.c ∧ Z.K=1 ∧ Z.Z=Z.B^2 := by
  have h := tested.e0
  have hb := B
  rw [Data.eq0,c0,L0_eq,k_eq,y_eq,p_eq,e] at h
  have hc : Z.B=Z.c := by
    rw [div_self (one_div_pos.mpr hb).ne'] at h
    linarith
  have g := tested.e3
  rw [Data.eq3,J11_eq,H11_eq,y_eq,p_eq,← hc] at g
  have hk₀ := K
  have hk : Z.K=1 := by
    field_simp at g
    rw [mul_zero] at g
    have h' := (mul_eq_zero.mp g).resolve_left (sq_pos_of_pos hb).ne'
    linarith
  have i := tested.e4
  have hz := zpos
  rw [Data.eq4,J22_eq,H22_eq,iv_eq,p_eq,hk,← hc] at i
  field_simp at i
  exact ⟨hc,hk,by linarith⟩
end Upper.Start

end PL01.Family.TwoQuery.Slate
