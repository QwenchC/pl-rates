import Family.Optimal
/-! Precise interval on which the class is harder than normalized p-strong convexity. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family
variable {p ℓ h z : ℝ}

lemma strict_crit_slope (κ : Param) (hz : 0 ≤ z) :
    rho' κ z < critical' κ z := by
  let t := tau κ z
  have ht : 0 < t := tau_pos κ hz
  have hm := Mpos z
  have h1 : z < M z := (sq_lt_sq₀ hz hm.le).mp (by rw [Msq];linarith)
  have h2 : t < M t := (sq_lt_sq₀ ht.le (Mpos _).le).mp (by rw [Msq];linarith)
  have hy : M z*z ≤ Ycrit κ z := by
    unfold Ycrit
    linarith only [mul_lt_mul_of_pos_left h1 hm,Msq z,one_div_pos.mpr κ.ha]
  have h3 : M z*(z*t-1)<M t*Ycrit κ z := by
    linarith only [hm,mul_le_mul_of_nonneg_right hy ht.le,
      mul_lt_mul_of_pos_right h2 (Ycrit_pos κ z)]
  rw [rho',critical',Xcrit_eq,critK]
  apply mul_lt_mul_of_pos_right _ (sigma_pos κ hz)
  apply lt_of_mul_lt_mul_left _ hm.le
  rw [← mul_assoc _ _ (Ycrit κ z),mul_div_cancel₀ _ hm.ne']
  linarith only [mul_lt_mul_of_pos_left h3 (mul_pos κ.npos (rho_pos κ z))]

lemma strict_crit_slope_lower (κ : Param) (hz : 0 ≤ z) :
    0 < rho' κ z + κ.a/(1+κ.a)*critical' κ z := by
  have ha := κ.ha
  have hr := rho_pos κ z
  have hn := κ.npos
  have ht := tau_pos κ hz
  have h1 : -κ.n*rho κ z ≤ rho κ z * Xcrit κ z (root κ z) := by
    rw [Xcrit_eq]
    linarith only [mul_nonneg (mul_pos hn hr).le (mul_nonneg hz ht.le)]
  have h2 : 1 ≤ κ.a/(1+κ.a)*Ycrit κ z := by
    unfold Ycrit
    field_simp
    linarith only [mul_nonneg ha.le (sq_nonneg z)]
  have h3 : κ.n*rho κ z < critK κ z := by
    have hh : M z < M (tau κ z) := by
      apply (sq_lt_sq₀ (Mpos _).le (Mpos _).le).mp
      rw [Msq,Msq]
      exact add_lt_add_right ((sq_lt_sq₀ hz ht.le).mpr (tau_gt κ hz)) _
    rw [critK,lt_div_iff₀ (Mpos z)]
    exact mul_lt_mul_of_pos_left hh (mul_pos hn hr)
  rw [rho',critical',← mul_assoc (κ.a/(1+κ.a)),← add_mul]
  apply mul_pos _ (sigma_pos κ hz)
  linarith only [h1,h3,mul_le_mul_of_nonneg_left h2 (critK_pos κ z).le]

lemma critical_le_rho (κ : Param) (hz : 0 ≤ z) : critical κ z ≤ rho κ z := by
  obtain ⟨C⟩ := critical_case κ hz
  exact (sq_le_sq₀ C.step C.rpos.le).mp C.d_bound

lemma crit_gap_high (κ : Param) (hz : 0 ≤ z) : critical κ z < rho κ z := by
  have h : StrictMonoOn (fun t => critical κ t-rho κ t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) ((critical_cont κ).sub (rho_cont κ))
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    have hd := (critical_der κ ht).sub (rho_der κ ht)
    rw [hd.deriv]
    exact sub_pos.mpr (strict_crit_slope κ ht.le)
  have h1 : z < z+1 := by linarith
  have h2 := h hz (hz.trans h1.le) h1
  linarith only [h2,critical_le_rho κ (hz.trans h1.le)]

lemma crit_gap_low (κ : Param) (hz : 0 ≤ z) :
    1-κ.a/(1+κ.a)*(1+critical κ z) < rho κ z := by
  let f x := rho κ x+κ.a/(1+κ.a)*critical κ x
  have h : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      ((rho_cont κ).add (continuousOn_const.mul (critical_cont κ)))
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    have hd := (rho_der κ ht).add ((critical_der κ ht).const_mul (κ.a/(1+κ.a)))
    change 0 < deriv (rho κ + (fun x => κ.a/(1+κ.a)*critical κ x)) t
    rw [hd.deriv]
    exact strict_crit_slope_lower κ ht.le
  have h0 := low_strict_gap κ (root_pos κ le_rfl) le_rfl
  rw [lowD_end κ,lowR_end κ] at h0
  have hh := h.monotoneOn (le_refl (0:ℝ)) hz hz
  unfold f at hh
  linarith only [hh,h0]

theorem middle_gap (κ : Param) (hh : 1 < h) (hh' : h < 1+boundary κ) :
    max (1-κ.a/(1+κ.a)*h) (h-1) < factor κ h := by
  have hd := sub_pos.mpr hh
  rcases le_or_gt (h-1) (critical κ 0) with h2|h2
  · obtain ⟨hv,he⟩ := lowSolve_spec κ hd h2
    have h1 := low_strict_gap κ hv.1 hv.2
    rw [he,add_sub_cancel] at h1
    have hv' := (lowR_anti κ).antitoneOn (Ioc_subset_Icc_self hv)
      (right_mem_Icc.mpr (root_pos κ le_rfl).le) hv.2
    rw [lowR_end κ] at hv'
    have h3 := factor_low κ hd h2
    rw [add_sub_cancel] at h3
    rw [h3]
    exact max_lt h1 ((h2.trans_lt (crit_gap_high κ le_rfl)).trans_le hv')
  · obtain ⟨hz,he⟩ := critSolve_spec κ h2.le (by linarith only [hh'])
    have h1 := crit_gap_low κ hz
    have h3 := crit_gap_high κ hz
    have h4 := factor_crit κ hz
    rw [he,add_sub_cancel] at h1 h4
    rw [he] at h3
    rw [h4]
    exact max_lt h1 h3

lemma high_order (κ : Param) (hh : 1+boundary κ ≤ h) : 1-κ.a/(1+κ.a)*h ≤ h-1 := by
  have hh' : boundary κ ≤ h-1 := by linarith
  have h1 := boundary_eq κ
  have h2 := boundary_lt κ
  have h3 := mul_pos (mul_pos κ.Apos (boundary_pos κ)) (sub_pos.mpr h2)
  have h4 := mul_le_mul_of_nonneg_left hh' κ.ha.le
  unfold quadPoly B Param.n Param.A at h1
  unfold Param.A at h3
  have ha := κ.ha
  field_simp
  linarith only [h1,h3,h4,hh']

theorem strict_gap (H : Interior p ℓ) (hh : 1 < h)
    (hh' : h < 1+boundary (param H)) : scRate p h < rate p ℓ h := by
  have hx := middle_gap (param H) hh hh'
  change max (1-(param H).p*h) (h-1) < _ at hx
  rw [param_p H] at hx
  rw [rate_interior H (zero_lt_one.trans hh)]
  have hz := (sub_pos.mpr hh).le.trans (le_max_right (1-p*h) (h-1))
  exact (sq_lt_sq₀ hz (hz.trans hx.le)).mpr hx

theorem gap_other (H : Interior p ℓ) (hp : 0 < h)
    (hh : h ≤ 1 ∨ 1+boundary (param H) ≤ h) : scRate p h = rate p ℓ h := by
  rw [rate_interior H hp,scRate]
  rcases hh with h1|h1
  · have h2 : h-1 ≤ 1-p*h := by
      linarith only [h1,H.hp',mul_le_mul_of_nonneg_left h1 H.hp.le]
    rw [max_eq_left h2,factor,ite_eq_left h1]
    change _ = (1-(param H).p*h)^2
    rw [param_p]
  · have h2 := high_order (param H) h1
    change 1-(param H).p*h ≤ h-1 at h2
    rw [param_p H] at h2
    rw [max_eq_right h2,factor_high (param H) (by linarith only [h1])]

theorem gap_iff (H : Interior p ℓ) (hp : 0 < h) :
    scRate p h < rate p ℓ h ↔ 1 < h ∧ h < 1+boundary (param H) := by
  refine ⟨?_,fun hh => strict_gap H hh.1 hh.2⟩
  intro hx
  exact ⟨lt_of_not_ge (fun hn => hx.ne (gap_other H hp (Or.inl hn))),
    lt_of_not_ge (fun hn => hx.ne (gap_other H hp (Or.inr hn)))⟩

#print axioms gap_iff
end PL01.Family
