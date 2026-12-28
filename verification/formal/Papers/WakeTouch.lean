import Papers.WakeTest
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}

/-- A lower barrier in which the multiplier of the time increment need
only be continuous. In particular the path itself need not be differentiable. -/
lemma touch {P U : ℝ → ℝ} (hc : ContinuousOn P (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ico a b, ∃ (F R : ℝ → ℝ) (d r : ℝ),
      HasDerivAt F d x ∧ HasDerivAt U r x ∧ ContinuousAt R x ∧ r*R x≤d ∧
      ∀ y∈Set.Ioc x b,F y-F x-(U y-U x)*R y≤P y-P x)
    (hab : a≤b) : P a≤P b := by
  have H : -P b≤ -P a := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (f:=fun y => -P y)
      (B:=fun _ => -P a) (B':=fun _ => 0) hc.neg le_rfl continuousOn_const
      (fun _ _ => (hasDerivAt_const _ _).hasDerivWithinAt) ?_ (Set.right_mem_Icc.mpr hab)
    intro x hx ε hε
    obtain ⟨F,R,d,r,hf,hu,hr,h,hb⟩ := hd x hx
    have hL := ((hu.tendsto_slope.mul (hr.tendsto.mono_left nhdsWithin_le_nhds)).sub
      hf.tendsto_slope).mono_left (show 𝓝[>] x ≤ 𝓝[≠] x from
        nhdsWithin_mono _ fun _ h => ne_of_gt h)
    apply Eventually.frequently
    filter_upwards [hL.eventually (gt_mem_nhds (lt_of_le_of_lt (sub_nonpos.mpr h) hε)),
      Ioc_mem_nhdsGT hx.2] with y hy he
    apply lt_of_le_of_lt _ (mem_Iio.mp hy)
    have h₀ := sub_pos.mpr he.1
    simp only [slope_def_field]
    field_simp
    linarith only [hb y he]
  exact neg_le_neg_iff.mp H

end PL01.Family.Coin.Fixed.Core.Saddle
