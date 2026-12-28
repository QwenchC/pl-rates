import Papers.TansyMoments
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate
open PL01.Family.TwoQuery.Pattern
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
namespace Upper.Start
open Data

lemma rest : Z.U=Z.B ∧ Z.X=Z.B^2/2 ∧ Z.V=Z.B^2/2 := by
  obtain ⟨hc,hk,hz⟩ := coordinates
  have hb := B
  have hu := tested.e2
  rw [Data.eq2,P12_eq,iv_eq,p_eq,e,hk,hz,← hc] at hu
  have hb₁ := qU_eq
  rw [hb₁] at hu
  field_simp at hu
  have hU : Z.U=Z.B := by
    apply mul_left_cancel₀ (pow_pos hb 3).ne'
    linarith
  have h := tested.e5
  rw [Data.eq5,P10_eq,a01,H11_eq,y_eq,hk,← hc,e] at h
  have hX : Z.X=Z.B^2/2 := by
    simp only [zero_mul,mul_zero,zero_div,div_one,zero_add,add_zero] at h
    field_simp at h
    linarith
  have hV := tested.e1
  rw [Z.eq1_value,Data.lead,Data.extra,Data.tailTerm,Data.plusTerm,Data.endTerm,
    W0_eq,tau_eq,c0,L0_eq,e,← hc] at hV
  norm_num at hV
  field_simp at hV
  refine ⟨hU,hX,?_⟩
  apply mul_left_cancel₀ (sq_pos_of_pos hb).ne'
  linarith

theorem solution : Z.X=Z.c^2/2 ∧ Z.B=Z.c ∧ Z.Z=Z.c^2 ∧ Z.U=Z.c ∧ Z.K=1 ∧ Z.V=Z.c^2/2 := by
  obtain ⟨hc,hk,hz⟩ := coordinates
  rw [rest.1,rest.2.1,rest.2.2,hz,hk,hc]
  simp
lemma excess_zero : Z.excess=0 := by simp [Data.excess,a11,e]
theorem difference_zero : readsep 0=0 := by
  change Z.sep=0
  have hb := B
  rw [Z.expose_sep,Data.namedsep,n_eq,r_eq,R_eq,v_eq,coordinates.2.2,coordinates.2.1,
    excess_zero,p_eq,rest.1,rest.2.1,e]
  simp only [zero_mul,mul_zero,zero_div,mul_one,sub_self]
  field_simp
  ring
end Upper.Start

end PL01.Family.TwoQuery.Slate
