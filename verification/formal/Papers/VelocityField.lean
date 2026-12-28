import PL01.Descent
/-! Uniformly bounded descent fields and scalar comparison on a Hilbert space. -/
open Set Filter Asymptotics Metric
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace PL01
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [CompleteSpace E]

/-- A clipped negative gradient integrates on an arbitrary finite interval.
A strict barrier above the target avoids a uniqueness assumption on level sets. -/
theorem clipped_descent_cont {f : E → ℝ} {g : E → E} {L a w S : ℝ} (x : E)
    (grad : ∀ u, HasGradientAt f (g u) u)
    (L0 : 0 ≤ L) (lip : ∀ u v, ‖g u-g v‖ ≤ L*‖u-v‖)
    (a0 : 0 < a) (S0 : 0 < S) (hs : a*S < w)
    (level : ∀ t ∈ Icc (0:ℝ) S, ∀ u, f x - w*t + a/2*t^2 < f u → w-a*t < ‖g u‖) :
    ∃ Y V : ℝ → E, Y 0 = 0 ∧ ContinuousOn V (Icc 0 S) ∧
      (∀ t ∈ Icc (0:ℝ) S, HasDerivWithinAt Y (V t) (Icc 0 S) t ∧ ‖V t‖ ≤ 1) ∧
      ∀ t ∈ Icc (0:ℝ) S, f (x+Y t) ≤ f x - w*t + a/2*t^2 := by
  let δ := w-a*S
  have hδ : 0 < δ := sub_pos.mpr hs
  let F := fun u => clip δ (g u)
  let J : ℝ≥0 := ⟨2/δ*L, by positivity⟩
  have hf : LipschitzWith J F := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm, dist_eq_norm]
    refine (clip_lip hδ (g u) (g v)).trans ?_
    change 2/δ*‖g u-g v‖ ≤ 2/δ*L*‖u-v‖
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (lip u v) (by positivity)
  let t₀ : Icc (0:ℝ) S := ⟨0, left_mem_Icc.mpr S0.le⟩
  let A : ℝ≥0 := ⟨S,S0.le⟩
  have flow : IsPicardLindelof (fun _ => F) t₀ x A 0 1 J := by
    apply IsPicardLindelof.of_time_independent _ hf.lipschitzOnWith
    · simp only [NNReal.coe_one,NNReal.coe_zero,t₀,sub_zero,sub_self,max_eq_left S0.le,one_mul]
      exact le_rfl
    · intro u _
      simpa [F] using clip_norm hδ (g u)
  obtain ⟨U,hU,hD⟩ := flow.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  change U 0 = x at hU
  change ∀ t ∈ Icc (0:ℝ) S, HasDerivWithinAt U (F (U t)) (Icc 0 S) t at hD
  refine ⟨fun t => U t - x,fun t => F (U t),sub_eq_zero.mpr hU,?_,?_,?_⟩
  · exact hf.continuous.comp_continuousOn (fun t ht => (hD t ht).continuousWithinAt)
  · exact fun t ht => ⟨(hD t ht).sub_const _,clip_norm hδ _⟩
  intro t ht
  simp only [add_sub_cancel]
  have hgf (r : ℝ) (hr : r ∈ Icc (0:ℝ) S) :=
    apply_chain (grad _) (hD r hr)
  by_contra! hn
  let ε := f (U t) - (f x-w*t+a/2*t^2)
  have hε : 0 < ε := sub_pos.mpr hn
  let B (r : ℝ) := f x-w*r+a/2*r^2+ε/2
  have dh (r : ℝ) : HasDerivAt B (-(w-a*r)) r := by
    unfold B
    convert! (((hasDerivAt_id' r).const_mul w).const_sub (f x) |>.add
      (((hasDerivAt_id' r).pow 2).const_mul (a/2)) |>.add_const (ε/2)) using 1
    ring
  have bound (r : ℝ) (hr : r ∈ Ico (0:ℝ) S) (he : f (U r) = B r) :
      ⟪g (U r),F (U r)⟫ < -(w-a*r) := by
    have hh := level r ⟨hr.1,hr.2.le⟩ (U r) (by unfold B at he; linarith)
    have hn' : δ < ‖g (U r)‖ := lt_of_le_of_lt
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hr.2.le a0.le) w) hh
    have hn0 := hδ.trans hn'
    simp only [F, clip, max_eq_right hn'.le, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    rw [neg_mul, inv_mul_eq_div, sq, mul_div_cancel_right₀ _ hn0.ne']
    exact neg_lt_neg hh
  have hx : f (U 0) ≤ B 0 := by rw [hU]; unfold B; linarith
  have hcomp := image_le_of_deriv_right_lt_deriv_boundary'
      (f := fun r => f (U r)) (f' := fun r => ⟪g (U r), F (U r)⟫)
      (B := B) (B' := fun r => -(w-a*r))
      (fun r hr => (hgf r hr).continuousWithinAt)
      (fun r hr => (hgf r ⟨hr.1,hr.2.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hr.2) (Icc_subset_Icc_left hr.1)))
      hx (fun r _ => (dh r).continuousAt.continuousWithinAt)
      (fun r _ => (dh r).hasDerivWithinAt) bound ht
  change f (U t) ≤ f x-w*t+a/2*t^2+ε/2 at hcomp
  unfold ε at *
  linarith

end PL01
