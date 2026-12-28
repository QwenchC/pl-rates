import Papers.Template
/-! Stationary one-arc templates with arbitrary lower negative curvature. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q : ℝ} 

theorem stationary (k : Param) (hm : 0 < k.m) :
    ∃ M : Lift Plane, ∃ o x B Y, M.m=k.m ∧ Template M o x B k.p (starStep k) (Remote.optimumAt k) Y 0 := by
  let C := zig k
  let D := C.cutTail axes 1
  let z := C.iteratePt axes 0
  let G := C.finite axes 1
  obtain ⟨b₀,hb⟩ := compact_cloud D hm
  have he : G.f (step G (starStep k) z) = Remote.optimumAt k*G.f z := by
    simpa only [Function.iterate_one,pow_one,starStep,G,z,Remote.optimumAt] using C.finite_ratio axes 1
  have ht : step G (starStep k) z=C.iteratePt axes 1 := by
    simpa only [Function.iterate_one,starStep] using C.finite_trajectory axes (le_refl 1)
  refine ⟨D.trace.lift,D.endPt,z,b₀,G.g z,rfl,hb,?_,D.trace.objective_pl,?_,near D,?_⟩
  · refine ⟨⟨k.pl_pos,k.pl_lt⟩,?_,Remote.optimum_mem k,?_,fun _ => hb.global_bound,
      strict_vertex C axes (Nat.zero_le 1) hb,?_,he,?_,?_,by change ‖G.g z-G.g z‖≤0*‖G.g z‖;simp⟩
    · exact add_pos zero_lt_one (critical_pos k (star_spec k).1.le)
    · change 0 < G.f z
      unfold G z
      rw [(C.finite_hit axes (Nat.zero_le 1)).2]
      have := k.ha
      positivity
    · change 2*(Remote.optimumAt k*G.f z)<‖step G (starStep k) z-D.endPt‖^2
      rw [← he,ht]
      exact strict_vertex C axes (le_refl 1) hb
    · intro t
      have hh := C.saddle_last axes (zig_cos k) 0 t
      rw [← C.finite_trajectory axes (le_refl 1),C.finite_ratio axes 1,pow_one] at hh
      exact hh
    change (C.finite axes 1).g (C.iteratePt axes 0) ≠ 0
    rw [(C.finite_hit axes (Nat.zero_le 1)).1]
    exact norm_pos_iff.mp (C.grad_norm_pos axes 0)
  · intro y hy
    exact (mul_pos (half_pos k.pl_pos) (sq_pos_of_pos (norm_sub_pos_iff.mpr hy))).trans_le (D.growth y)
  intro y hy hy'
  exact improve C axes hm (zig_tilt hm) hy hy'

end PL01.Family.Ties
