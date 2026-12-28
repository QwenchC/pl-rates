import Family.WBack
/-! Read the terminal support, the energy and the angle off a single reflected arc. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
variable {κ : Param}

theorem face (A : Pattern κ d r) :
    Touch (A.finite axes 1) κ.p κ.lower (1+d) 0 r (cos A.sumAng) (energyAt κ A.z)
      (A.iteratePt axes 0) (A.iteratePt axes 1) := by
  let D := A.cutTail axes 1
  have h0 := A.finite_hit axes (Nat.zero_le 1)
  have h1 := A.finite_hit axes (le_refl 1)
  have hn (i : ℕ) : ‖A.gradAt axes i‖ = M A.z*r^i :=
    A.gnorm _ (pow_pos A.rpos i)
  refine ⟨⟨D.trace.objective_pl,D.trace.objective_lower,D.trace.objective_nn,
      ⟨D.endPt,D.trace.zero_at_end (k:=(D.endPt,0)) D.end_mem rfl⟩⟩,
    ?_,A.rpos,?_,?_,?_,?_,?_,?_⟩
  · rw [h0.2]
    have ha := κ.ha
    positivity
  · rw [zero_div,zero_smul,add_zero,h0.1,A.step_relation]
  · rw [h1.2,h0.2,pow_one,pow_zero,one_mul]
  · rw [h1.1,h0.1,hn,hn]
    ring
  · rw [h1.1,h0.1,hn]
    let B := A.basis axes 0
    have he : ⟪(A.nextAxes B).e,B.e⟫=cos A.sumAng := by
      rw [real_inner_comm]
      simp only [Pattern.nextAxes,Axes.flip,Axes.T,inner_neg_right,inner_add_right,
        real_inner_smul_right,real_inner_self_eq_norm_sq,B.en,B.eu]
      ring
    rw [Pattern.gradAt,Pattern.gradAt,Pattern.g,Pattern.g,
      real_inner_smul_left,real_inner_smul_right,show ⟪(A.basis axes 1).e,(A.basis axes 0).e⟫=cos A.sumAng from he]
    ring
  · rw [h0.1,h0.2,hn,pow_zero,mul_one,pow_zero,one_mul,Msq,energyAt]
    have ha := κ.ha
    field_simp
  intro u
  rw [h1.1]
  exact A.last_strong axes 1 u

end Relative
end PL01.Family
