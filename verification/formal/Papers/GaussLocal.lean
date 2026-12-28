import Papers.GaussError
/-! Local curvature after Gaussian smoothing, by a first moment tail estimate. -/
open Real Set Filter MeasureTheory Metric
open scoped RealInnerProductSpace Topology ENNReal NNReal ContDiff
noncomputable section
namespace PL01.Family.Gauss
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {D : Type v} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

variable [CompleteSpace E] {F : Smooth E} {p q R s ℓ : ℝ} {x y o : E}

lemma inside (hR : 0 < R) (hp : 0 < p)
    (hh : ∀ z ∈ ball o (2*R), ∀ w ∈ ball o (2*R),
      F.f z + ⟪F.g z,w-z⟫ + p/2*‖w-z‖^2 ≤ F.f w)
    (hx : ‖x-o‖ ≤ R) (hy : ‖y-o‖ ≤ R)
    (hs : (p+1)*slopeErr E s ≤ (p-q)*R) :
    (smooth F s).f x+⟪(smooth F s).g x,y-x⟫+q/2*‖y-x‖^2 ≤ (smooth F s).f y := by
  let H := ‖y-x‖^2
  let C := (p+1)/(2*R)*H
  have hH : 0 ≤ H := sq_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  let B := fun t : E => p/2*H-C*(|s| * ‖t‖)
  have hu : Integrable B (law E) := (integrable_const _).sub
    ((moment1.const_mul |s|).const_mul C)
  have hint : q/2*H ≤ ∫ t, B t ∂law E := by
    unfold B
    rw [integral_sub (integrable_const _) ((moment1.const_mul |s|).const_mul C),
      integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul]
    change q/2*H ≤ p/2*H-C*slopeErr E s
    unfold C
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hs hH]
  apply le_trans (add_le_add le_rfl hint)
  apply tangent F s x y B hu
  intro t
  rcases lt_or_ge (|s| * ‖t‖) R with ht|ht
  · have hloc (z : E) (hz : ‖z-o‖ ≤ R) : z+s • t ∈ ball o (2*R) := by
      rw [mem_ball,dist_eq_norm,show z+s • t-o=z-o+s • t by abel]
      apply lt_of_le_of_lt (norm_add_le _ _)
      rw [norm_smul,Real.norm_eq_abs]
      linarith only [hz,ht]
    have h := hh _ (hloc x hx) _ (hloc y hy)
    rw [add_sub_add_right_eq_sub] at h
    exact le_trans (add_le_add le_rfl (sub_le_self _ (mul_nonneg hC (by positivity)))) h
  · have ht' : (p+1)/2*H ≤ C*(|s| * ‖t‖) := calc
      _ = C*R := by unfold C; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hC
    have h := (abs_le.mp (F.quadratic (x+s • t) (y-x))).1
    rw [show x+s • t+(y-x)=y+s • t by abel] at h
    unfold B
    unfold H at ht' ⊢
    linarith only [h,ht']

lemma far (B : Basin F p o) (hq : 0 < q) (hp : q < p) (hR : 0 < R)
    (hs : 2*p*slopeErr E s ≤ (p-q)/2*(p*R))
    (hv : 2*p*q*valueErr E s ≤ (p-q)/2*(p*R)^2)
    (hx : R ≤ ‖x-o‖) : 2*q*(smooth F s).f x ≤ ‖(smooth F s).g x‖^2 := by
  have h := B.pos
  have ha := (mul_le_mul_of_nonneg_left hx h.le).trans (B.g_lower x)
  have h1 := (norm_sub_norm_le (F.g x) ((smooth F s).g x))
  rw [norm_sub_rev] at h1
  have h2 := h1.trans (slope_bound F s x)
  have h3 := (abs_le.mp (value_bound_uniform F s x)).2
  have h4 := hs.trans (mul_le_mul_of_nonneg_left ha (by linarith only [hp]))
  have h5 := hv.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos h hR).le ha 2) (by linarith only [hp]))
  apply le_of_mul_le_mul_left _ h
  linarith only [mul_le_mul_of_nonneg_left h3 (mul_pos h hq).le,
    mul_le_mul_of_nonneg_right h4 (norm_nonneg (F.g x)),h5,
    mul_le_mul_of_nonneg_left (B.pl x) hq.le,
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h.le (norm_nonneg (F.g x))),
    mul_nonneg h.le (sq_nonneg (‖F.g x‖-‖(smooth F s).g x‖))]

end PL01.Family.Gauss
