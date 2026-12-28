import Family.LowArc
/-! Complete sharp normalized rate under PL for 0 < p < 1, 0 < h. -/
open Set Filter Real
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {z v h d p s : ℝ}

/-- Inverting the first increasing scalar function on its range. -/
def lowSolve (κ : Param) (d : ℝ) := if h : 0 < d ∧ d ≤ critical κ 0
  then (solve_low κ h.1 h.2).exists.choose else 0
/-- Inverting the second increasing scalar function on its range. -/
def critSolve (κ : Param) (d : ℝ) := if h : critical κ 0 ≤ d ∧ d < boundary κ
  then (solve_critical κ h.1 h.2).exists.choose else 0

lemma lowSolve_spec (κ : Param) (hd : 0 < d) (hd' : d ≤ critical κ 0) :
    lowSolve κ d ∈ Ioc 0 (root κ 0) ∧ lowD κ (lowSolve κ d) = d := by
  rw [lowSolve,dite_eq_left ⟨hd,hd'⟩]
  exact (solve_low κ hd hd').exists.choose_spec
lemma critSolve_spec (κ : Param) (hd : critical κ 0 ≤ d) (hd' : d < boundary κ) :
    0 ≤ critSolve κ d ∧ critical κ (critSolve κ d) = d := by
  rw [critSolve,dite_eq_left ⟨hd,hd'⟩]
  exact (solve_critical κ hd hd').exists.choose_spec

/-- The amplitude contraction. The objective gap contracts by its square. -/
def factor (κ : Param) (h : ℝ) :=
  if h ≤ 1 then 1-κ.a/(1+κ.a)*h
  else if h-1 < critical κ 0 then lowR κ (lowSolve κ (h-1))
  else if h-1 < boundary κ then rho κ (critSolve κ (h-1))
  else h-1


lemma factor_low (κ : Param) (hd : 0 < d) (hd' : d ≤ critical κ 0) :
    factor κ (1+d) = lowR κ (lowSolve κ d) := by
  rw [factor,ite_eq_right (by linarith : ¬1+d ≤ 1),add_sub_cancel_left]
  rcases hd'.eq_or_lt with he|he
  · subst d
    have h := critical_lt κ (le_refl (0:ℝ))
    rw [ite_eq_right (lt_irrefl _),ite_eq_left h]
    have h1 := critSolve_spec κ le_rfl h
    have hz : critSolve κ (critical κ 0) = 0 := (critical_mono κ).injOn h1.1
      (le_refl (0:ℝ)) h1.2
    have h2 := lowSolve_spec κ hd le_rfl
    have hv : lowSolve κ (critical κ 0) = root κ 0 :=
      (lowD_mono κ).injOn (Ioc_subset_Icc_self h2.1)
        (right_mem_Icc.mpr (root_pos κ le_rfl).le) (h2.2.trans (lowD_end κ).symm)
    rw [hz,hv,lowR_end κ]
  · rw [ite_eq_left he]

lemma factor_crit (κ : Param) (hz : 0 ≤ z) :
    factor κ (1+critical κ z) = rho κ z := by
  have h := (critical_mono κ).monotoneOn (le_refl (0:ℝ)) hz hz
  have hh := critical_lt κ hz
  have hs := critSolve_spec κ h hh
  have heq := (critical_mono κ).injOn hs.1 hz hs.2
  rw [factor,ite_eq_right (by linarith only [critical_pos κ hz] : ¬1+critical κ z ≤ 1),
    add_sub_cancel_left,ite_eq_right h.not_gt,ite_eq_left hh,heq]

lemma factor_high (κ : Param) (hh : boundary κ ≤ h-1) : factor κ h=h-1 := by
  have h0 := (critical_lt κ (le_refl (0:ℝ))).le.trans hh
  rw [factor,ite_eq_right (by linarith [boundary_pos κ] : ¬h ≤ 1),ite_eq_right h0.not_gt,ite_eq_right hh.not_gt]

theorem middle_pattern (κ : Param) (hd : 0 < d) (hd' : d < boundary κ) :
    Nonempty (Pattern κ d (factor κ (1+d))) := by
  rcases le_or_gt d (critical κ 0) with h|h
  · rw [factor_low κ hd h]
    obtain ⟨hv,he⟩ := lowSolve_spec κ hd h
    have hh := low_pattern κ hv.1 hv.2
    rwa [he] at hh
  · obtain ⟨hz,he⟩ := critSolve_spec κ h.le hd'
    have hh := critical_case κ hz
    rw [← factor_crit κ hz,he] at hh
    exact hh
lemma quad_sharp {ℓ : ℝ} (hl : ℓ ≤ p) (hs : 0 < s) (hs' : s ≤ 1) (hp : p ≤ s) (h : ℝ) :
    Sharp p ℓ h ((1-h*s)^2) := by
  let F := quad Plane hs.le hs'
  refine ⟨F,axes.e,quad_pl _ _ hp,strong_quad _ _ (hl.trans hp),?_,?_,?_,?_⟩
  · intro u
    change 0 ≤ s/2*‖u‖^2
    positivity
  · exact ⟨0,by change s/2*‖(0:Plane)‖^2 = 0;simp⟩
  · change 0 < s/2*‖axes.e‖^2
    rw [axes.en]
    positivity
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have he (v : Plane) : F.f (step F h v) = (1-h*s)^2*F.f v :=
        quad_step hs.le hs' v h
      rw [Function.iterate_succ_apply',he,ih,pow_succ' ((1-h*s)^2) n,mul_assoc]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {F : Smooth E}

lemma at_boundary (κ : Param) (pl : PL F κ.p) (hl : Strong F κ.lower)
    (hf : ∀ x, 0 ≤ F.f x) (x : E) :
    F.f (x-(1+boundary κ) • F.g x) ≤ boundary κ^2*F.f x := by
  have hc : Continuous F.f := continuous_iff_continuousAt.mpr (fun u =>
    (F.grad u).hasFDerivAt.continuousAt)
  have hd : Tendsto (fun z => x-(1+critical κ z) • F.g x) atTop
      (𝓝 (x-(1+boundary κ) • F.g x)) :=
    tendsto_const_nhds.sub (((critical_limit κ).const_add 1).smul tendsto_const_nhds)
  apply le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp hd)
    (((rho_limit κ).pow 2).mul_const (F.f x))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with z hz
  obtain ⟨C⟩ := critical_case κ hz
  exact C.step_bound pl hl (hf x)

/-- The comparison at the boundary propagates to every larger step,
even if 1 + m (h - 1) becomes nonpositive. -/
lemma propagate {q : ℝ} (hq : 0 < q) (hd : q ≤ d) (hn : ∀ u, 0 ≤ F.f u)
    (x : E) (hb : F.f (x-(1+q) • F.g x) ≤ q^2*F.f x) :
    F.f (x-(1+d) • F.g x) ≤ d^2*F.f x := by
  let y := x-(1+q) • F.g x
  have hu : ‖F.g y‖^2 ≤ 2*q^2*F.f x := (F.descent hn y).trans (by
    unfold y;linarith only [hb])
  have hv := F.descent hn x
  have hm : ‖F.g y‖*‖F.g x‖ ≤ 2*q*F.f x := by
    apply le_of_mul_le_mul_left _ hq
    linarith only [hu,mul_le_mul_of_nonneg_left hv (sq_nonneg q),
      sq_nonneg (‖F.g y‖-q*‖F.g x‖)]
  let t := d-q
  have ht := sub_nonneg.mpr hd
  have h1 := (le_abs_self _).trans (F.quadratic y (-(t • F.g x)))
  rw [show y+ -(t • F.g x) = x-(1+d) • F.g x by unfold y t;module,
    inner_neg_right,real_inner_smul_right,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at h1
  have h2 := (neg_le_abs _).trans ((abs_real_inner_le_norm (F.g y) (F.g x)).trans hm)
  change F.f y ≤ _ at hb
  unfold t at h1
  linarith only [hb,h1,mul_le_mul_of_nonneg_left h2 ht,mul_le_mul_of_nonneg_left hv (sq_nonneg (d-q))]

theorem normalized_rate (κ : Param) (hh : 0 < h) :
    Exact κ.p κ.lower h (factor κ h ^ 2) := by
  have hp := κ.pl_pos
  have hp' := κ.pl_lt
  rcases le_or_gt h 1 with hl|hl
  · rw [factor,ite_eq_left hl,mul_comm (κ.a/(1+κ.a)) h]
    refine ⟨?_,quad_sharp κ.lower_le.le hp hp'.le le_rfl h⟩
    intro E _ _ _ F pl _ hf
    exact iterate_bound (sq_nonneg _) (fun x => low_step hp hp' hh hl pl (hf x))
  rcases lt_or_ge (h-1) (boundary κ) with hm|hm
  · obtain ⟨C⟩ := middle_pattern κ (sub_pos.mpr hl) hm
    have he := C.exact_rate
    rwa [add_sub_cancel] at he
  · rw [factor_high κ hm]
    refine ⟨?_,?_⟩
    · intro E _ _ _ F pl hb hf
      apply iterate_bound (sq_nonneg _)
      intro x
      have hh' := propagate (boundary_pos κ) hm hf x (at_boundary κ pl hb hf x)
      rwa [add_sub_cancel] at hh'
    · rw [show (h-1)^2 = (1-h*1)^2 by ring]
      exact quad_sharp κ.lower_le.le zero_lt_one le_rfl hp'.le h

#print axioms normalized_rate
end PL01.Family
