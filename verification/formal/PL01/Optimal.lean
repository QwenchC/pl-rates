import PL01.Rate
/-! Exact optimizer of the constant-step objective over the whole stable interval. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01
variable {a z h p : ℝ}

def direction (a z : ℝ) := Xcrit z (root a z)

lemma direction_cont (ha : 0 < a) : ContinuousOn (direction a) (Ici 0) := by
  have h := root_cont ha
  unfold direction Xcrit
  fun_prop

lemma direction_mono (ha : 0 < a) : StrictMonoOn (direction a) (Ici 0) := by
  intro x hx y hy h
  have hi := root_increasing ha hx hy h
  have hx' := root_pos ha hx
  have hy' : 0 ≤ y := hy
  unfold direction Xcrit
  have hv : 0 < 2*root a x+x := by linarith only [hx',show 0 ≤ x from hx]
  linarith only [mul_pos (sub_pos.mpr h) hv,mul_nonneg hy'
    (by linarith only [h,hi] : 0 ≤ 2*root a y+y-(2*root a x+x))]

lemma star_unique (ha : 0 < a) : ∃! z, 0 ≤ z ∧ direction a z = 0 := by
  have hs : direction a 0 < 0 := by simp [direction,Xcrit]
  have he : 0 < direction a 1 := by
    unfold direction Xcrit
    linarith only [root_pos ha zero_le_one]
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    ((direction_cont ha).mono Icc_subset_Ici_self) ⟨hs.le,he.le⟩
  refine ⟨z,⟨hz.1,hz'⟩,?_⟩
  rintro y ⟨hy,h⟩
  exact (direction_mono ha).injOn hy hz.1 (h.trans hz'.symm)

def starZ (a : ℝ) := if h : 0 < a then (star_unique h).exists.choose else 0
def bestStep (p : ℝ) := 1+critical (p/(1-p)) (starZ (p/(1-p)))

lemma star_spec (ha : 0 < a) : 0 < starZ a ∧ direction a (starZ a) = 0 := by
  rw [starZ,dite_eq_left ha]
  obtain ⟨h,h'⟩ := (star_unique ha).exists.choose_spec
  refine ⟨lt_of_le_of_ne h ?_,h'⟩
  intro he
  rw [← he] at h'
  simp [direction,Xcrit] at h'

lemma star_interval (ha : 0 < a) : starZ a ∈ Ioo 0 (1/√3) := by
  obtain ⟨hp,he⟩ := star_spec ha
  refine ⟨hp,?_⟩
  apply (sq_lt_sq₀ hp.le (by positivity)).mp
  rw [div_pow,sq_sqrt (by norm_num : (0:ℝ)≤3)]
  unfold direction Xcrit at he
  linarith only [he,mul_lt_mul_of_pos_left (root_gt ha hp.le) hp]

lemma star_equation (ha : 0 < a) :
    F a (starZ a) ((1-starZ a^2)/(2*starZ a)) = 0 := by
  obtain ⟨hp,he⟩ := star_spec ha
  unfold direction Xcrit at he
  have hh : (1-starZ a^2)/(2*starZ a) = root a (starZ a) := by
    rw [div_eq_iff (by positivity)]
    linarith only [he]
  rw [hh,root_eq ha hp.le]

theorem star_characterization (ha : 0 < a) (hz : z ∈ Ioo 0 (1/√3)) :
    F a z ((1-z^2)/(2*z)) = 0 ↔ z = starZ a := by
  refine ⟨?_,fun h => h.symm ▸ star_equation ha⟩
  intro h
  have h1 := (sq_lt_sq₀ hz.1.le (by positivity)).mpr hz.2
  rw [div_pow,sq_sqrt (by norm_num : (0:ℝ)≤3)] at h1
  have hp := hz.1
  have h2 : z < (1-z^2)/(2*z) := by rw [lt_div_iff₀ (by positivity)];linarith only [h1]
  have he := root_unique ha hp.le h2 h
  have hc : direction a z = 0 := by
    rw [direction,Xcrit,← he]
    field_simp
    ring
  exact (star_unique ha).unique ⟨hp.le,hc⟩ ⟨(star_spec ha).1.le,(star_spec ha).2⟩

theorem rho_down (ha : 0 < a) : StrictAntiOn (rho a) (Icc 0 (starZ a)) := by
  obtain ⟨hc,he⟩ := star_spec ha
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ((rho_cont ha).mono Icc_subset_Ici_self) ?_
  intro z hz
  rw [interior_Icc] at hz
  have h := (direction_mono ha hz.1.le hc.le hz.2).trans_eq he
  rw [(rho_der ha hz.1).deriv,rho']
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (rho_pos ha _) h) (sigma_pos ha hz.1.le)

theorem rho_up (ha : 0 < a) : StrictMonoOn (rho a) (Ici (starZ a)) := by
  obtain ⟨hc,he⟩ := star_spec ha
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ((rho_cont ha).mono (Ici_subset_Ici.mpr hc.le)) ?_
  intro z hz
  rw [interior_Ici,mem_Ioi] at hz
  have hp := hc.trans hz
  have h := he.symm.trans_lt (direction_mono ha hc.le hp.le hz)
  rw [(rho_der ha hp).deriv,rho']
  exact mul_pos (mul_pos (rho_pos ha _) h) (sigma_pos ha hp.le)

lemma rho_min (ha : 0 < a) (hz : 0 ≤ z) (hne : z ≠ starZ a) :
    rho a (starZ a) < rho a z := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact rho_down ha ⟨hz,h.le⟩ (right_mem_Icc.mpr (star_spec ha).1.le) h
  · exact rho_up ha (le_refl (starZ a)) h.le h

lemma star_before (ha : 0 < a) : rho a (starZ a) < boundary a := by
  have h : starZ a < starZ a+1 := by linarith
  refine (rho_up ha (le_refl (starZ a)) h.le h).trans_le ?_
  apply ge_of_tendsto (rho_limit ha)
  filter_upwards [eventually_ge_atTop (starZ a+1)] with x hx
  exact (rho_up ha).monotoneOn h.le (h.le.trans hx) hx

lemma min_factor (ha : 0 < a) (hne : h ≠ 1+critical a (starZ a)) :
    rho a (starZ a) < factor a h := by
  have hv := root_pos ha (le_refl (0:ℝ))
  have hs := rho_min ha le_rfl (star_spec ha).1.ne
  rcases le_or_gt h 1 with h1|h1
  · rw [factor,ite_eq_left h1]
    have ht := lowR_anti ha (left_mem_Icc.mpr hv.le) (right_mem_Icc.mpr hv.le) hv
    rw [lowR_start ha,lowR_end ha] at ht
    have he : 1/(1+a) = 1-a/(1+a) := by field_simp; ring
    exact (hs.trans ht).trans_le (by linarith only [he,mul_le_mul_of_nonneg_left h1 (pl_ratio ha).1.le])
  have hd := sub_pos.mpr h1
  rcases le_or_gt (h-1) (critical a 0) with h2|h2
  · have h3 := (lowSolve_spec ha hd h2).1
    have h4 := (lowR_anti ha).antitoneOn (Ioc_subset_Icc_self h3) (right_mem_Icc.mpr hv.le) h3.2
    have he := factor_low ha hd h2
    rw [add_sub_cancel] at he
    rw [lowR_end ha] at h4
    exact (hs.trans_le h4).trans_eq he.symm
  rcases lt_or_ge (h-1) (boundary a) with h3|h3
  · obtain ⟨hz,he⟩ := critSolve_spec ha h2.le h3
    have ht : critSolve a (h-1) ≠ starZ a := by
      intro h'
      rw [h'] at he
      exact hne (by linarith only [he])
    have hf := factor_crit ha hz
    rw [he,add_sub_cancel] at hf
    rw [hf]
    exact rho_min ha hz ht
  · rw [factor_high ha h3]
    exact (star_before ha).trans_le h3

theorem bestStep_mem (hp : 0 < p) (hp' : p < 1) :
    bestStep p ∈ Ioo 1 (1+boundary (p/(1-p))) := by
  have ha := div_pos hp (sub_pos.mpr hp')
  have hz := (star_spec ha).1.le
  exact ⟨lt_add_of_pos_right _ (critical_pos ha hz),add_lt_add_right (critical_lt ha hz) _⟩

theorem best_rate (hp : 0 < p) (hp' : p < 1) : rate p (bestStep p) =
    (rho (p/(1-p)) (starZ (p/(1-p))))^2 := by
  have ha := div_pos hp (sub_pos.mpr hp')
  rw [rate,bestStep,factor_crit ha (star_spec ha).1.le]

theorem optimal_step (hp : 0 < p) (hp' : p < 1) (hne : h ≠ bestStep p) :
    rate p (bestStep p) < rate p h := by
  have ha := div_pos hp (sub_pos.mpr hp')
  rw [best_rate hp hp',rate]
  have ht := min_factor ha hne
  exact (sq_lt_sq₀ (rho_pos ha _).le ((rho_pos ha _).trans ht).le).mpr ht

theorem optimal_N (hp : 0 < p) (hp' : p < 1) (hne : h ≠ bestStep p) {N : ℕ} (hn : 0 < N) :
    rate p (bestStep p)^N < rate p h^N :=
  pow_lt_pow_left₀ (optimal_step hp hp' hne) (sq_nonneg _) hn.ne'

#print axioms optimal_N

lemma strict_crit_slope (ha : 0 < a) (hz : 0 ≤ z) :
    rho' a z < critical' a z := by
  let v := root a z
  let t := 2*v+z
  have hv : 0 < v := root_pos ha hz
  have ht : 0 < t := by unfold t;positivity
  have hm := Mpos z
  have h1 : z < M z := (sq_lt_sq₀ hz hm.le).mp (by rw [Msq];linarith)
  have h2 : t < M t := (sq_lt_sq₀ ht.le (Mpos _).le).mp (by rw [Msq];linarith)
  have hy : M z*z ≤ Ycrit a z := by
    unfold Ycrit
    linarith only [mul_lt_mul_of_pos_left h1 hm,Msq z,b_gt ha]
  have h3 : M z*Xcrit z v < M t*Ycrit a z := by
    change M z*(z*t-1)<_
    linarith only [hm,mul_le_mul_of_nonneg_right hy ht.le,
      mul_lt_mul_of_pos_right h2 (Ycrit_pos ha z)]
  rw [rho',critical']
  apply mul_lt_mul_of_pos_right _ (sigma_pos ha hz)
  apply lt_of_mul_lt_mul_left _ hm.le
  have h4 : (2+critical a z)*M z = rho a z*M t := critical_eq a z
  change M z*(rho a z*Xcrit z v) < _
  linarith only [mul_lt_mul_of_pos_left h3 (rho_pos ha z),congrArg (fun x => x*Ycrit a z) h4]

lemma strict_crit_slope_lower (ha : 0 < a) (hz : 0 ≤ z) :
    0 < rho' a z + a/(1+a)*critical' a z := by
  have he : a/(1+a)*(2*b a-1) = 1 := by unfold b A;field_simp;ring
  have hv := root_pos ha hz
  have hr := rho_pos ha z
  have hh := critical_pos ha hz
  have h1 : -rho a z ≤ rho a z * Xcrit z (root a z) := by
    unfold Xcrit
    linarith only [mul_nonneg hr.le (mul_nonneg hz (by positivity : 0 ≤ 2*root a z+z))]
  have h2 : 1 ≤ a/(1+a)*Ycrit a z := by
    unfold Ycrit
    linarith only [he,mul_nonneg (pl_ratio ha).1.le (sq_nonneg z)]
  rw [rho',critical',← mul_assoc (a/(1+a)),← add_mul]
  apply mul_pos _ (sigma_pos ha hz)
  linarith only [h1,hh,rho_lt ha hz,
    mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2+critical a z)]

lemma crit_gap_high (ha : 0 < a) (hz : 0 ≤ z) : critical a z < rho a z := by
  have h : StrictMonoOn (fun t => critical a t-rho a t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) ((critical_cont ha).sub (rho_cont ha))
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    have hd := (critical_der ha ht).sub (rho_der ha ht)
    rw [hd.deriv]
    exact sub_pos.mpr (strict_crit_slope ha ht.le)
  have h1 : z < z+1 := by linarith
  have h2 := h hz (hz.trans h1.le) h1
  linarith only [h2,critical_le_rho ha (hz.trans h1.le)]

lemma crit_gap_low (ha : 0 < a) (hz : 0 ≤ z) :
    1-a/(1+a)*(1+critical a z) < rho a z := by
  let f x := rho a x+a/(1+a)*critical a x
  have h : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      ((rho_cont ha).add (continuousOn_const.mul (critical_cont ha)))
    intro t ht
    rw [interior_Ici,mem_Ioi] at ht
    have hd := (rho_der ha ht).add ((critical_der ha ht).const_mul (a/(1+a)))
    change 0 < deriv (rho a + (fun x => a/(1+a)*critical a x)) t
    rw [hd.deriv]
    exact strict_crit_slope_lower ha ht.le
  have h0 := low_strict_gap ha (root_pos ha le_rfl) le_rfl
  rw [lowD_end ha,lowR_end ha] at h0
  have hh := h.monotoneOn (le_refl (0:ℝ)) hz hz
  unfold f at hh
  linarith only [hh,h0]

theorem middle_gap (ha : 0 < a) (hh : 1 < h) (hh' : h < 1+boundary a) :
    max (1-a/(1+a)*h) (h-1) < factor a h := by
  have hd := sub_pos.mpr hh
  rcases le_or_gt (h-1) (critical a 0) with h2|h2
  · obtain ⟨hv,he⟩ := lowSolve_spec ha hd h2
    have h1 := low_strict_gap ha hv.1 hv.2
    rw [he,add_sub_cancel] at h1
    have hv' := (lowR_anti ha).antitoneOn (Ioc_subset_Icc_self hv)
      (right_mem_Icc.mpr (root_pos ha le_rfl).le) hv.2
    rw [lowR_end ha] at hv'
    have h3 := factor_low ha hd h2
    rw [add_sub_cancel] at h3
    rw [h3]
    exact max_lt h1 ((h2.trans_lt (crit_gap_high ha le_rfl)).trans_le hv')
  · obtain ⟨hz,he⟩ := critSolve_spec ha h2.le (by linarith only [hh'])
    have h1 := crit_gap_low ha hz
    have h3 := crit_gap_high ha hz
    have h4 := factor_crit ha hz
    rw [he,add_sub_cancel] at h1 h4
    rw [he] at h3
    rw [h4]
    exact max_lt h1 h3

def scRate (p h : ℝ) := max (1-p*h) (h-1) ^ 2

theorem strict_gap (hp : 0 < p) (hp' : p < 1) (hh : 1 < h)
    (hh' : h < 1+boundary (p/(1-p))) : scRate p h < rate p h := by
  have hx := middle_gap (div_pos hp (sub_pos.mpr hp')) hh hh'
  rw [convert_p hp hp'] at hx
  have hz := (sub_pos.mpr hh).le.trans (le_max_right (1-p*h) (h-1))
  exact (sq_lt_sq₀ hz (hz.trans hx.le)).mpr hx

lemma high_order (ha : 0 < a) (hh : 1+boundary a ≤ h) : 1-a/(1+a)*h ≤ h-1 := by
  have hh' : boundary a ≤ h-1 := by linarith
  have h1 := boundary_eq ha
  have h2 := boundary_lt ha
  have h3 := mul_pos (mul_pos (apos ha) (boundary_pos ha)) (sub_pos.mpr h2)
  have h4 := mul_le_mul_of_nonneg_left hh' (apos ha).le
  unfold A at h1 h3 h4
  field_simp
  linarith only [h1,h3,h4]

theorem gap_other (hp : 0 < p) (hp' : p < 1)
    (hh : h ≤ 1 ∨ 1+boundary (p/(1-p)) ≤ h) : scRate p h = rate p h := by
  have ha := div_pos hp (sub_pos.mpr hp')
  rw [rate,scRate]
  rcases hh with h1|h1
  · have h2 : h-1 ≤ 1-p*h := by
      linarith only [h1,hp',mul_le_mul_of_nonneg_left h1 hp.le]
    rw [max_eq_left h2,factor,ite_eq_left h1,convert_p hp hp']
  · have h2 := high_order ha h1
    rw [convert_p hp hp'] at h2
    rw [max_eq_right h2,factor_high ha (by linarith only [h1])]

#print axioms strict_gap
#print axioms gap_other
end PL01
