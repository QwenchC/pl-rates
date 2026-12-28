import Papers.ContactDerivative
/-! At equality the lower curvature eigenvalue is incompatible with stationarity. -/
open Real Set Filter
open scoped Topology RealInnerProductSpace ContDiff
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {κ : Param} {F : Smooth E} {x y v : E} {H : E →L[ℝ] E} {p h ℓ z r d : ℝ}

lemma exclude_face (B : Attains F x (1+d) r) (hH : HasFDerivAt F.g H x)
    (hd : 0 ≤ d) (hr : d < r) (hc : r < 1-ℓ*(1+d)) (hg : 0 < ‖F.g x‖)
    (hn : ‖F.g (step F (1+d) x)‖ = r*‖F.g x‖)
    (he : H (endpoint F x d) = ℓ • endpoint F x d) : False := by
  let v := F.g (step F (1+d) x)
  let c := 1-ℓ*(1+d)
  have hs := B.stationary hH (endpoint F x d)
  rw [he,smul_smul,show endpoint F x d-((1+d)*ℓ) • endpoint F x d =
    (1-((1+d)*ℓ)) • endpoint F x d by module,real_inner_smul_right,endpoint,
    inner_sub_right,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    inner_sub_right,inner_neg_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (F.g x) (F.g (step F (1+d) x)),hn] at hs
  have heq : (r^2-c*d)*⟪F.g x,v⟫ = (c-d)*r^2*‖F.g x‖^2 := by
    unfold v c
    linarith only [hs]
  have hr₀ := hd.trans_lt hr
  have hcr : r < c := hc
  have hc₀ := hr₀.trans hcr
  have hd' := sub_pos.mpr (hr.trans hcr)
  have gap : |r^2-c*d| < (c-d)*r := by
    rw [abs_lt]
    exact ⟨by linarith only [mul_pos (sub_pos.mpr hr) (add_pos hc₀ hr₀)],
      by linarith only [mul_pos (sub_pos.mpr hcr) (add_pos_of_pos_of_nonneg hr₀ hd)]⟩
  have had := abs_real_inner_le_norm (F.g x) v
  have nn : ‖v‖ = r*‖F.g x‖ := hn
  rw [nn] at had
  have hl := (mul_le_mul_of_nonneg_left had (abs_nonneg (r^2-c*d))).trans_lt
    (mul_lt_mul_of_pos_right gap (by positivity))
  rw [← abs_mul,heq,abs_of_nonneg (by positivity)] at hl
  linarith only [hl]

lemma upper_scale (κ : Param) (hz : 0 ≤ z) :
    rho κ z < 1-κ.lower*(1+critical κ z) := by
  have h1 : (1-κ.lower*(1+critical κ z))*κ.n = critK κ z := by
    have hn : κ.lower*κ.n = -κ.m := div_mul_cancel₀ _ κ.npos.ne'
    have he : κ.n=1-κ.m := rfl
    linarith only [critical_eq κ z,he,hn,congrArg (fun r => r * critical κ z) hn]
  apply lt_of_mul_lt_mul_right _ κ.npos.le
  rw [h1,critK,lt_div_iff₀ (Mpos z),mul_comm (rho κ z)]
  apply mul_lt_mul_of_pos_left _ (mul_pos κ.npos (rho_pos _ _))
  exact sqrt_lt_sqrt (by positivity)
    (add_lt_add_right ((sq_lt_sq₀ hz (tau_pos _ hz).le).mpr (tau_gt _ hz)) _)

lemma Peak.irregular (A : Peak κ z F x y) : ¬ DifferentiableAt ℝ F.g x := by
  intro hh
  have B : Attains F x (1+critical κ z) (rho κ z) := by
    refine ⟨fun v => (canonical κ A.interior.le).step_bound A.pl A.lower (A.nonneg v),?_⟩
    rw [← A.move,A.hit]
  refine exclude_face B hh.hasFDerivAt (critical_pos _ A.interior.le).le
    (crit_gap_high _ A.interior.le) (upper_scale _ A.interior.le) A.pos_grad ?_
    (A.eigen hh.hasFDerivAt)
  rw [← A.move]
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (rho_pos _ _).le (norm_nonneg _))).mp
    (A.active.1.trans (mul_pow _ _ 2).symm)

end PL01.Family
