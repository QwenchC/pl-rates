import Papers.AsterTerminal
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
namespace Fit
variable (X : Fit)

def matrix (i j : Fin 3) :=
  (physical X.A X.x X.y X.z i j+physical X.N X.x X.y X.z i j+
   (physical X.B X.x X.y X.z i j+physical X.J X.x X.y X.z i j))/X.u

structure Stationary : Prop where
  yy : X.matrix 1 1=2*X.a*X.y^2
  xy : X.matrix 0 1=X.a*X.y*(X.d+X.x)
  zz : X.matrix 2 2=X.a*X.z^2/X.u

def out := X.T.U 2+2*Dual.L X.P X.T 1 2
def adj := 2*Dual.L X.P X.T 0 2-X.d*X.P.U 2
lemma matrix_yy : X.matrix 1 1=X.y^2*X.sum 1 1/X.u := by
  simp only [matrix,physical₁₁,sum]
  ring
lemma matrix_xy : X.matrix 0 1=X.y*(X.sum 0 1+X.x*X.sum 1 1)/X.u := by
  simp only [matrix,physical₀₁,sum]
  ring
lemma matrix_zz : X.matrix 2 2=X.z^2*X.sum 2 2/X.u := by
  simp only [matrix,physical₂₂,sum]
  ring
lemma sum_eq (i j : Fin 3) : X.sum i j=2*X.a*Dual.L X.P X.T i j := by
  rw [X.moment,mul_div_cancel₀ _ (mul_pos two_pos X.pos).ne']

namespace Stationary
variable {X : Fit} (H : X.Stationary)
include H
lemma ll : Dual.L X.P X.T 1 1=X.u := by
  have h := H.yy
  rw [X.matrix_yy,X.sum_eq] at h
  have ha := X.pos
  have hy := X.hy
  have hu := X.gain
  field_simp at h
  exact h
lemma xy_eq : 2*Dual.L X.P X.T 0 1=X.d*X.u-X.u*X.x := by
  have h := H.xy
  rw [X.matrix_xy,X.sum_eq,X.sum_eq,H.ll] at h
  have ha := X.pos
  have hy := X.hy
  have hu := X.gain
  field_simp at h
  linarith
lemma rr : 2*Dual.L X.P X.T 2 2=1 := by
  have h := H.zz
  rw [X.matrix_zz,X.sum_eq] at h
  have ha := X.pos
  have hz := X.hz
  have hu := X.gain
  field_simp at h
  exact h
lemma balance : Balance X.P X.T X.Q X.d X.out X.adj := by
  refine ⟨X.weights,X.second_total,X.first_total,?_,?_,H.rr,?_,?_⟩
  · rw [X.u₁,H.ll]
  · rw [X.u₁,X.v₀,H.xy_eq]
  · rw [out];ring
  rw [adj];ring
end Stationary
end Fit

end PL01.Family.TwoQuery.Pattern
