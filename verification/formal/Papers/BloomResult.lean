import Papers.BloomLine
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Slate.Upper.Jacobian
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

lemma fd (v : Vec) : fderiv ℝ original (path 0) v=action v := by
  rw [← point_eq,local_eq.fderiv_eq]
  have ht : HasDerivAt (line v) v 0 := hasDerivAt_pi.mpr (along v)
  have h : DifferentiableAt ℝ slice (line v 0) := by rw [line_zero]; exact smooth
  have hh := h.hasFDerivAt.comp_hasDerivAt 0 ht
  rw [line_zero] at hh
  exact hh.unique (tangent v)

def actual : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of (fun i j => fderiv ℝ original (path 0) (Pi.single j 1) i)

theorem jacobian : actual=mat := by
  ext i j
  rw [actual,Matrix.of_apply,fd]
  fin_cases i <;> fin_cases j <;> simp +decide [action,mat] <;> ring

theorem determinant : actual.det= -(π/4)^5 := by
  rw [jacobian,det_mat,c,arctan_one]

end PL01.Family.TwoQuery.Slate.Upper.Jacobian
