import Papers.SailMatrix
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] {U : Set E} {f₀ : E → G}
  {a₀ b₀ : E}

omit [NormedSpace ℝ E] in
lemma point_continuity
    (h : ∀ᶠ x in 𝓝 a₀, ‖f₀ x-f₀ a₀‖≤k*‖x-a₀‖) : ContinuousAt f₀ a₀ := by
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h ?_
  have e : ContinuousAt (fun x => k*‖x-a₀‖) a₀ := by fun_prop
  simpa using e.tendsto

lemma chord (hu : Convex ℝ U)
    (h : ∀ a∈U, ∀ᶠ x in 𝓝 a, ‖f₀ x-f₀ a‖≤k*‖x-a‖)
    (ha : a₀∈U) (hb : b₀∈U) : ‖f₀ b₀-f₀ a₀‖≤k*‖b₀-a₀‖ := by
  let g := fun t : ℝ => a₀+t • (b₀-a₀)
  let f := fun t : ℝ => ‖f₀ (g t)-f₀ a₀‖
  let L := k*‖b₀-a₀‖
  have hg : Continuous g := by unfold g;fun_prop
  have hi : ∀ t∈Icc (0:ℝ) 1,g t∈U := by
    intro t ht
    have e : g t=(1-t) • a₀+t • b₀ := by unfold g;module
    rw [e]
    exact hu ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hf : ContinuousOn f (Icc 0 1) := by
    intro t ht
    have e := point_continuity (h _ (hi t ht))
    exact ((e.comp hg.continuousAt).sub continuousAt_const).norm.continuousWithinAt
  have h₀ : f 0≤L*0 := by simp [f,g]
  have h₁ : f 1≤L*1 := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (B:=fun x => L*x) (B':=fun _ => L)
      hf h₀ (by fun_prop) (fun t _ => ?_) ?_ ⟨zero_le_one,le_rfl⟩
    · simpa using ((hasDerivAt_id' t).const_mul L).hasDerivWithinAt (s:=Ici t)
    intro t ht r hr
    have he := h _ (hi t ⟨ht.1,ht.2.le⟩)
    apply Eventually.frequently
    filter_upwards [hg.continuousAt.continuousWithinAt.tendsto.eventually he,
      self_mem_nhdsWithin] with s hs st
    have hp := sub_pos.mpr (mem_Ioi.mp st)
    rw [slope_def_field,div_lt_iff₀ hp]
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right hr hp)
    have hl : f s-f t≤‖f₀ (g s)-f₀ (g t)‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_norm_le (f₀ (g s)-f₀ a₀) (f₀ (g t)-f₀ a₀)
    apply (hl.trans hs).trans
    rw [show g s-g t=(s-t) • (b₀-a₀) by unfold g;module,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
    unfold L
    exact le_of_eq (by ring)
  simpa [f,g,L] using h₁

end PL01.Family.Coin.Fixed.Core.Saddle
