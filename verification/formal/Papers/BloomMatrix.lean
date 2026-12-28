import Papers.BloomSlice
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Upper.Jacobian
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

def mat : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, -1, 0, 0, 0, 0;
     0, -c^3, 0, 0, 0, c^2;
     0, -c, 1, c, c^2, 0;
     0, -2*c, 0, 0, -c^2, 0;
     0, c, -1, 0, 0, 0;
     1, -3*c/2, 0, 0, -c^2/2, 0]

lemma det_mat : mat.det= -c^5 := by
  rw [Matrix.det_succ_column_zero,Finset.sum_eq_single (5 : Fin 6)]
  · rw [Matrix.det_succ_row_zero,Finset.sum_eq_single (0 : Fin 5)]
    · rw [Matrix.det_succ_row_zero,Finset.sum_eq_single (3 : Fin 4)]
      · rw [Matrix.det_fin_three]
        change (-1:ℝ)^5*1*((-1)^0*(-1)*((-1)^3*c^2*(1*0*0-1*(-c^2)*0-
          c*0*0+c*(-c^2)*(-1)+c^2*0*0-c^2*0*(-1))))= -c^5
        ring
      · intro i _ hi
        fin_cases i <;> first | exact (hi rfl).elim | exact mul_eq_zero.mpr (.inl (mul_eq_zero.mpr (.inr rfl)))
      · simp
    · intro i _ hi
      fin_cases i <;> first | exact (hi rfl).elim | exact mul_eq_zero.mpr (.inl (mul_eq_zero.mpr (.inr rfl)))
    · simp
  · intro i _ hi
    fin_cases i <;> first | exact (hi rfl).elim | exact mul_eq_zero.mpr (.inl (mul_eq_zero.mpr (.inr rfl)))
  · simp

theorem nonsingular : mat.det≠0 := by rw [det_mat];exact neg_ne_zero.mpr (pow_ne_zero _ pos.ne')

end PL01.Family.TwoQuery.Slate.Upper.Jacobian
