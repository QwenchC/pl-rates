import Papers.AsterMethod
open Real Set Filter MeasureTheory Function
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.TwoQuery.Pattern
open PL01.Family.TwoQuery.Dual
namespace Fit
variable (X : Fit)

def radius := √(2*(X.q-X.a*X.z^2))
lemma initial_pos : 0<Planar.initial X.a X.R := by
  rw [Planar.initial]; exact add_pos_of_nonneg_of_pos (Planar.cost_nn X.pos _) (by norm_num)

namespace Stationary
variable {X : Fit} (H : X.Stationary)
include H
lemma radius_sq : X.radius^2=2*(X.q-X.a*X.z^2) :=
  sq_sqrt (mul_nonneg two_pos.le H.third_bounds.1.le)
lemma radius_range : X.radius∈Ioo 0 X.z := by
  constructor
  · exact sqrt_pos.mpr (mul_pos two_pos H.third_bounds.1)
  exact (sqrt_lt (mul_nonneg two_pos.le H.third_bounds.1.le) X.hz.le).mpr (by linarith [H.third_bounds.2])
lemma cost_final : Planar.cost X.a X.radius+X.z^2=X.q/X.a := by
  rw [Planar.cost,H.radius_sq]
  have ha := X.pos
  field_simp
  ring
lemma terminal : X.Q*Planar.initial X.a X.R=Planar.terminal X.a X.radius X.z := by
  rw [Planar.terminal,Planar.initial,show Planar.cost X.a X.radius=X.q/X.a-X.z^2 by
    linarith [H.cost_final],Planar.cost]
  have ha := X.pos
  field_simp
  linarith [X.reference]
lemma base : Planar.Base X.a X.R X.r (1+X.d) X.x X.y X.z X.radius X.path₀ X.path₁ :=
  X.needs.base X.first.first X.next.second X.pos X.hy H.cost_final
lemma complete : ∃ u v : ℝ,Paths X.a
    (Planar.table X.a X.R X.r (1+X.d) X.x X.y X.z X.radius u v)
    ![X.path₀,X.path₁,Planar.finalPath X.a u v X.radius X.z] :=
  H.base.complete X.pos H.radius_range.1.le H.radius_range.2.le
lemma q_pos : 0<X.Q := by
  have hz := sq_pos_of_pos X.hz
  have h : 0<Planar.terminal X.a X.radius X.z :=
    add_pos_of_nonneg_of_pos (Planar.cost_nn X.pos _) (half_pos hz)
  exact pos_of_mul_pos_left (H.terminal.symm ▸ h) X.initial_pos.le
end Stationary
end Fit

end PL01.Family.TwoQuery.Pattern
