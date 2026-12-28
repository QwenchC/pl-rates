import Papers.Regular
/-! A compactly supported perturbation of the constant one, with arbitrarily small curvature. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace PL01.Family.Ties
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {κ : Param} {q p p' ℓ t s δ a b r d c : ℝ} {x y z o : E}
variable [CompleteSpace E] {M : Lift E} {B R C U : ℝ}
variable {F J : Smooth E} {H Q : ℝ} 
variable {K L : ℝ}

structure Gate (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (K : ℝ) extends Regular E K where
  radius : ℝ
  base : f 0=0
  pos : ∀ x, x ≠ 0 → 0 < f x
  nn : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ 1
  tail : ∀ x, radius ≤ ‖x‖ → f x=1

namespace Gate
variable (D : Gate E K)

lemma slope_zero (hK : 0 < K) : D.g 0=0 := by
  have h := D.self hK D.nn 0
  rw [D.base] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (D.g 0)])

lemma tail_zero {x : E} (hx : D.radius < ‖x‖) : D.g x=0 := by
  apply (D.grad _).unique
  have h : HasGradientAt (fun _ : E => (1:ℝ)) 0 x := by
    rw [hasGradientAt_iff_hasFDerivAt,map_zero]
    exact hasFDerivAt_const ..
  apply h.congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hx]
    with y hy using D.tail y hy.le

def adjust (ha : 0 < a) (h : a^2*K ≤ L) : Gate E L where
  f x := D.f (a • x)
  g x := a • D.g (a • x)
  grad x := by
    simpa only [sub_zero] using input_grad (x:=x) a 0
      (by rw [sub_zero];exact D.grad (a • x) : HasGradientAt D.f (D.g (a • x)) (a • (x-0)))
  lip x y := by
    have hh := D.lip (a • x) (a • y)
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at hh ⊢
    linarith only [mul_le_mul_of_nonneg_left hh ha.le,mul_le_mul_of_nonneg_right h (norm_nonneg (x-y))]
  radius := D.radius/a
  base := by rw [smul_zero,D.base]
  pos x hx := D.pos _ (smul_ne_zero ha.ne' hx)
  nn x := D.nn _
  le x := D.le _
  tail x hx := D.tail _ (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha];exact (div_le_iff₀' ha).mp hx)

lemma primitive (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] : ∃ K > 0, Nonempty (Gate E K) := by
  let f := fun x : E => smoothTransition (‖x‖^2) - 1
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1)
    intro x hx
    by_contra hn
    rw [mem_closedBall,dist_zero_right,not_le] at hn
    exact hx (sub_eq_zero.mpr (smoothTransition.one_of_one_le (by nlinarith : 1 ≤ ‖x‖^2)))
  have hd : ContDiff ℝ ∞ f :=
    (smoothTransition.contDiff.comp (contDiff_id.norm_sq ℝ)).sub contDiff_const
  obtain ⟨c,hc⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hs.fderiv ℝ)
    (hd.fderiv_right (m:=1) (by simp)) (by simp)
  refine ⟨(c:ℝ)+1,by positivity,⟨⟨⟨fun x => smoothTransition (‖x‖^2),gradient f,?_,?_⟩,1,?_,?_,
    fun x => smoothTransition.nonneg _,fun x => smoothTransition.le_one _,?_⟩⟩⟩
  · intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := ((hd.differentiable (by simp) x).hasGradientAt).hasFDerivAt.add_const 1
    simpa [f] using h
  · intro x y
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (zero_le_one' ℝ)) (norm_nonneg _))
    simpa only [gradient,← map_sub,LinearIsometryEquiv.norm_map,dist_eq_norm] using hc.dist_le_mul x y
  · simp [smoothTransition.zero_of_nonpos]
  · intro x hx;exact smoothTransition.pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hx))
  intro x hx
  exact smoothTransition.one_of_one_le (by nlinarith)

theorem small (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (hK : 0 < K) : Nonempty (Gate E K) := by
  obtain ⟨c,hc,⟨G⟩⟩ := primitive E
  exact ⟨G.adjust (Real.sqrt_pos.mpr (div_pos hK hc)) (by
    rw [Real.sq_sqrt (div_pos hK hc).le,div_mul_cancel₀ _ hc.ne'])⟩

end Gate

end PL01.Family.Ties
