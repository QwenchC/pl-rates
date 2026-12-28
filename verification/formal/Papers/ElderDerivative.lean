import Papers.ElderSlope
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Dual
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open MeasureTheory Metric Interp
open scoped RealInnerProductSpace Interval
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {R a t x y : ℝ} {X : ℝ → E} {d : Data E} {P T : Law a}

namespace Speed

omit [CompleteSpace E] in
lemma cauchy_slope {w : ℕ → E} (H : Speed R X) (K : Norming X w)
    (ht : t∈Ioo (0:ℝ) 1) (hr : HasDerivAt (reach X w) (cap X w t) t)
    (hd : ∀ i,DifferentiableAt ℝ (scalar X (w i)) t) :
    Cauchy (Filter.map (slope X t) (𝓝[≠] t)) := by
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,?_⟩
  intro ε hε
  obtain ⟨v,hv⟩ := H.near K ht hr hd (half_pos hε)
  refine ⟨ball v (ε/2),hv,?_⟩
  intro x hx y hy
  exact (dist_triangle_right x y v).trans_lt
    ((add_lt_add (mem_ball.mp hx) (mem_ball.mp hy)).trans_eq (add_halves _))

/-- Almost-everywhere norm differentiability for the Lipschitz paths
    of the interpolation theorem, including nonseparable Hilbert targets. -/
theorem differentiable_ae (H : Speed R X) :
    ∀ᵐ t ∂timeMeasure,DifferentiableAt ℝ X t := by
  obtain ⟨w,K⟩ := H.norming
  have hd : ∀ᵐ t,∀ i,t∈uIcc (0:ℝ) 1 → DifferentiableAt ℝ (scalar X (w i)) t :=
    ae_all_iff.mpr fun i => (H.scalar_ac K i).ae_differentiableAt
  have hi := (H.integral K).ae_hasDerivAt_integral
  filter_upwards [inner_ae,ae_restrict_of_ae hd,ae_restrict_of_ae hi] with t ht h₁ h₂
  have he : t∈uIcc (0:ℝ) 1 := by rw [uIcc_of_le zero_le_one];exact Ioo_subset_Icc_self ht
  have hc := H.cauchy_slope K ht (h₂ he 0 left_mem_uIcc) (fun i => h₁ i he)
  obtain ⟨v,hv⟩ := cauchy_map_iff_exists_tendsto.mp hc
  exact (hasDerivAt_iff_tendsto_slope.mpr hv).differentiableAt
end Speed

end PL01.Family.TwoQuery.Dual
