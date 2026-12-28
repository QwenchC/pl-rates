import Papers.AsterEndRows
import Papers.AsterVectorDelta
import Papers.AsterBetaPos
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
namespace Fit
variable (X : Fit)

lemma v₀_pos : 0<X.T.U 0 := by rw [X.v₀];exact mul_pos X.gain X.next.x_pos
lemma u₂_nn : 0≤X.P.U 2 := (X.P.law 2).total_pos
lemma movement_pos (j : Fin 3) : 0<X.raw₁ j/X.a :=
  div_pos (X.next.displacement_pos j) X.pos
lemma adj_eq : X.adj=X.P.U 2*(X.raw₁ 0/X.a)+X.T.U 0*(X.raw₁ 2/X.a) := by
  rw [adj,Dual.L,mul_add,X.fixed_2,X.fixed_0,show X.raw₀ 0=X.a*X.d+X.raw₁ 0 from
    sub_eq_iff_eq_add.mp X.first_delta]
  have ha := X.pos
  field_simp
  ring
lemma out_eq : X.out-1=X.P.U 2*(X.raw₁ 1/X.a)+2*X.T.L 1 2 := by
  rw [out,Dual.L,mul_add,X.fixed_2,show X.raw₀ 1=X.a+X.raw₁ 1 from
    sub_eq_iff_eq_add.mp X.next_delta]
  have ha := X.pos
  rw [show X.T.U 2=1-X.P.U 2 by linarith [X.weights]]
  field_simp
  ring

theorem signs : 1<1+X.d ∧ 1<X.out ∧ 0<X.adj := by
  refine ⟨lt_add_of_pos_right _ X.d_pos,sub_pos.mp ?_,?_⟩
  · rw [X.out_eq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg X.u₂_nn (X.movement_pos _).le)
      (mul_pos two_pos (X.next.matrix_pos X.pos _ _))
  rw [X.adj_eq]
  exact add_pos_of_nonneg_of_pos (mul_nonneg X.u₂_nn (X.movement_pos _).le)
    (mul_pos X.v₀_pos (X.movement_pos _))
end Fit

end PL01.Family.TwoQuery.Pattern
