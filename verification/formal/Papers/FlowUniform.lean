import Papers.ContinuousCone
/-! Explicit constants in the uniform, common-path version of Paper I, §3. -/
open Real Set Filter
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {κ : Param} {F : Smooth E} {x y v : E} {H : E →L[ℝ] E} {p h ℓ z r d : ℝ}

variable {w S ε η : ℝ}
omit [CompleteSpace E] in
lemma translate_error {u g : E} {A : ℝ} (he : 0 < η) (he' : η < 1/2)
    (hc : (A-η*‖g‖^2)*(1-η) ≤ ‖u-η • g‖^2) :
    A ≤ ‖u‖^2+η*(4*(‖u‖^2+‖g‖^2)) := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos he] at hc
  have hh := sq_nonneg ‖u+g‖
  rw [norm_add_sq_real] at hh
  apply le_of_mul_le_mul_right _ (by linarith only [he'] : 0<1-η)
  linarith only [hc,mul_nonneg he.le hh,
    mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr he'.le))
      (add_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖g‖))]

theorem common_path (hf : Strong F κ.lower) (hS : 0 < S) (hs : κ.a*S < w)
    (hval : 2*κ.a*F.f x = w^2+κ.a*‖F.g x‖^2) (pl : PL F κ.p)
    (he : 0 < ε) (he' : ε < 1/2) :
    ∃ Y : Walk (F.g x) κ w S ε, ContinuousOn Y.V (Icc 0 S) ∧
      ∀ R : ℝ, ∀ t ∈ Icc (0:ℝ) S, ∀ u : E, ‖u-(x-F.g x)‖ ≤ R →
        2*F.f u ≤ (w-κ.a*t)^2/κ.a+‖u-(x-F.g x+Y.Y t)‖^2+
          ε*(4*((R+S)^2+‖F.g x‖^2)) := by
  obtain ⟨η,hη,hη',Y,hY⟩ := continuous_cones hf hS hs hval pl he he'
  refine ⟨Y.toWalk,hY,?_⟩
  intro R t ht u hu
  let v := u-(x-F.g x+Y.Y t)
  have hv : ‖v‖ ≤ R+S := by
    unfold v
    rw [← sub_sub]
    exact (norm_sub_le _ _).trans (add_le_add hu ((Y.bound ht).trans ht.2))
  have ha := Y.cone t ht u
  rw [← sub_sub u] at ha
  have hb := translate_error hη (hη'.trans_lt he') ha
  have hc : η*(4*(‖v‖^2+‖F.g x‖^2)) ≤ ε*(4*((R+S)^2+‖F.g x‖^2)) :=
    mul_le_mul hη' (mul_le_mul_of_nonneg_left (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) hv 2) le_rfl) (by norm_num)) (by positivity) he.le
  unfold v at hc
  linarith only [hb,hc]

end PL01.Family
