import Family.Endpoints
/-! Unique optimal constant stepsize. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family
variable {p ℓ h z : ℝ}

def direction (κ : Param) (z : ℝ) := Xcrit κ z (root κ z)

lemma direction_cont (κ : Param) : ContinuousOn (direction κ) (Ici 0) := by
  have h := root_cont κ
  unfold direction Xcrit
  fun_prop

lemma direction_mono (κ : Param) : StrictMonoOn (direction κ) (Ici 0) := by
  intro x hx y hy h
  have hi := root_increasing κ hx hy h
  have hv := (lt_div_iff₀ κ.npos).mp (tau_gt κ hy)
  have h1 := mul_pos κ.npos (sub_pos.mpr h)
  have h2 : 0 < root κ y+κ.m*(y+x) := by
    unfold Param.n at h1 hv
    linarith only [hv,h1,show 0 ≤ x from hx]
  unfold direction Xcrit
  linarith only [mul_pos (sub_pos.mpr h) h2,mul_le_mul_of_nonneg_left hi.le (show 0 ≤ x from hx)]

lemma direction_zero (κ : Param) : direction κ 0<0 := by
  simpa [direction,Xcrit] using κ.npos
lemma direction_one (κ : Param) : 0<direction κ 1 := by
  rw [direction,Xcrit_eq,one_mul]
  exact mul_pos κ.npos (sub_pos.mpr (tau_gt κ zero_le_one))

lemma star_unique (κ : Param) : ∃! z, 0 ≤ z ∧ direction κ z = 0 := by
  obtain ⟨z,hz,hz'⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    ((direction_cont κ).mono Icc_subset_Ici_self) ⟨(direction_zero κ).le,(direction_one κ).le⟩
  refine ⟨z,⟨hz.1,hz'⟩,?_⟩
  rintro y ⟨hy,h⟩
  exact (direction_mono κ).injOn hy hz.1 (h.trans hz'.symm)

def starZ (κ : Param) := (star_unique κ).exists.choose
def starStep (κ : Param) := 1+critical κ (starZ κ)

lemma star_spec (κ : Param) : 0 < starZ κ ∧ direction κ (starZ κ) = 0 := by
  obtain ⟨h,h'⟩ := (star_unique κ).exists.choose_spec
  exact ⟨((direction_mono κ).lt_iff_lt (le_refl (0:ℝ)) h).mp
    ((direction_zero κ).trans_eq h'.symm),h'⟩

lemma star_interval (κ : Param) : starZ κ ∈ Ioo 0 1 := by
  obtain ⟨hp,he⟩ := star_spec κ
  exact ⟨hp,((direction_mono κ).lt_iff_lt hp.le (show (0:ℝ) ≤ 1 by norm_num)).mp (he.trans_lt (direction_one κ))⟩

lemma star_product (κ : Param) : starZ κ*tau κ (starZ κ)=1 := by
  have hh := (star_spec κ).2
  rw [direction,Xcrit_eq,mul_eq_zero] at hh
  exact sub_eq_zero.mp (hh.resolve_left κ.npos.ne')

def starV (κ : Param) (z : ℝ) := κ.n/z-κ.m*z

lemma star_root (κ : Param) : starV κ (starZ κ) = root κ (starZ κ) := by
  obtain ⟨hp,he⟩ := star_spec κ
  unfold direction Xcrit at he
  rw [starV,sub_eq_iff_eq_add,div_eq_iff hp.ne']
  linarith only [he]

lemma star_equation (κ : Param) : F κ (starZ κ) (starV κ (starZ κ)) = 0 := by
  rw [star_root,root_eq κ (star_spec κ).1.le]

theorem star_characterization (κ : Param) (hz : 0 < z) (hl : z < starV κ z) :
    F κ z (starV κ z) = 0 ↔ z = starZ κ := by
  refine ⟨?_,fun h => h.symm ▸ star_equation κ⟩
  intro h
  have he := root_unique κ hz.le hl h
  have hc : direction κ z = 0 := by
    rw [direction,Xcrit,← he,starV,sub_add_cancel,mul_div_cancel₀ _ hz.ne',sub_self]
  exact (star_unique κ).unique ⟨hz.le,hc⟩ ⟨(star_spec κ).1.le,(star_spec κ).2⟩

theorem rho_down (κ : Param) : StrictAntiOn (rho κ) (Icc 0 (starZ κ)) := by
  obtain ⟨hc,he⟩ := star_spec κ
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ((rho_cont κ).mono Icc_subset_Ici_self) ?_
  intro z hz
  rw [interior_Icc] at hz
  have h := (direction_mono κ hz.1.le hc.le hz.2).trans_eq he
  rw [(rho_der κ hz.1).deriv,rho']
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (rho_pos κ _) h) (sigma_pos κ hz.1.le)

theorem rho_up (κ : Param) : StrictMonoOn (rho κ) (Ici (starZ κ)) := by
  obtain ⟨hc,he⟩ := star_spec κ
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ((rho_cont κ).mono (Ici_subset_Ici.mpr hc.le)) ?_
  intro z hz
  rw [interior_Ici,mem_Ioi] at hz
  have hp := hc.trans hz
  have h := he.symm.trans_lt (direction_mono κ hc.le hp.le hz)
  rw [(rho_der κ hp).deriv,rho']
  exact mul_pos (mul_pos (rho_pos κ _) h) (sigma_pos κ hp.le)

lemma rho_min (κ : Param) (hz : 0 ≤ z) (hne : z ≠ starZ κ) :
    rho κ (starZ κ) < rho κ z := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact rho_down κ ⟨hz,h.le⟩ (right_mem_Icc.mpr (star_spec κ).1.le) h
  · exact rho_up κ (le_refl (starZ κ)) h.le h

lemma star_before (κ : Param) : rho κ (starZ κ) < boundary κ := by
  have h : starZ κ < starZ κ+1 := by linarith
  refine (rho_up κ (le_refl (starZ κ)) h.le h).trans_le ?_
  apply ge_of_tendsto (rho_limit κ)
  filter_upwards [eventually_ge_atTop (starZ κ+1)] with x hx
  exact (rho_up κ).monotoneOn h.le (h.le.trans hx) hx

lemma min_factor (κ : Param) (hne : h ≠ 1+critical κ (starZ κ)) :
    rho κ (starZ κ) < factor κ h := by
  have ha := κ.ha
  have hv := root_pos κ (le_refl (0:ℝ))
  have hs := rho_min κ le_rfl (star_spec κ).1.ne
  rcases le_or_gt h 1 with h1|h1
  · rw [factor,ite_eq_left h1]
    have ht := lowR_anti κ (left_mem_Icc.mpr hv.le) (right_mem_Icc.mpr hv.le) hv
    rw [lowR_start κ,lowR_end κ] at ht
    have he : 1/(1+κ.a) = 1-κ.a/(1+κ.a) := by field_simp; ring
    exact (hs.trans ht).trans_le (by linarith only [he,mul_le_mul_of_nonneg_left h1 (pl_ratio ha).1.le])
  have hd := sub_pos.mpr h1
  rcases le_or_gt (h-1) (critical κ 0) with h2|h2
  · have h3 := (lowSolve_spec κ hd h2).1
    have h4 := (lowR_anti κ).antitoneOn (Ioc_subset_Icc_self h3) (right_mem_Icc.mpr hv.le) h3.2
    have he := factor_low κ hd h2
    rw [add_sub_cancel] at he
    rw [lowR_end κ] at h4
    exact (hs.trans_le h4).trans_eq he.symm
  rcases lt_or_ge (h-1) (boundary κ) with h3|h3
  · obtain ⟨hz,he⟩ := critSolve_spec κ h2.le h3
    have ht : critSolve κ (h-1) ≠ starZ κ := by
      intro h'
      rw [h'] at he
      exact hne (by linarith only [he])
    have hf := factor_crit κ hz
    rw [he,add_sub_cancel] at hf
    rw [hf]
    exact rho_min κ hz ht
  · rw [factor_high κ h3]
    exact (star_before κ).trans_le h3

lemma starStep_mem (κ : Param) : starStep κ ∈ Ioo 1 (1+boundary κ) := by
  have hz := (star_spec κ).1.le
  exact ⟨lt_add_of_pos_right _ (critical_pos κ hz),add_lt_add_right (critical_lt κ hz) _⟩

theorem interior_optimal (κ : Param) (hne : h ≠ starStep κ) :
    factor κ (starStep κ)^2 < factor κ h^2 := by
  rw [starStep,factor_crit κ (star_spec κ).1.le]
  have ht := min_factor κ hne
  exact (sq_lt_sq₀ (rho_pos κ _).le ((rho_pos κ _).trans ht).le).mpr ht

open scoped Classical in
def bestStep (p ℓ : ℝ) := if H : Interior p ℓ then starStep (param H) else 2/(1+p)

lemma bestStep_mem (H : Valid p ℓ) : bestStep p ℓ ∈ Ico 1 2 := by
  rw [bestStep]
  by_cases hi : Interior p ℓ
  · rw [dite_eq_left hi]
    have hi' := starStep_mem (param hi)
    exact ⟨hi'.1.le,hi'.2.trans (by linarith only [boundary_lt (param hi)])⟩
  rw [dite_eq_right hi]
  have hp := H.hp
  rw [mem_Ico,le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith only [H.hp',hp]

lemma sc_min (H : Valid p ℓ) (hne : h ≠ 2/(1+p)) :
    scRate p (2/(1+p)) < scRate p h := by
  have hp := H.hp
  have he : 1-p*(2/(1+p))=2/(1+p)-1 := by field_simp;ring
  have hn : 0 ≤ 2/(1+p)-1 := by rw [sub_nonneg,le_div_iff₀ (by positivity)];linarith only [H.hp']
  unfold scRate
  rw [he,max_self]
  have h1 : 2/(1+p)-1 < max (1-p*h) (h-1) := by
    rcases lt_or_gt_of_ne hne with h1|h1
    · exact lt_max_of_lt_left (by linarith only [he,mul_lt_mul_of_pos_left h1 hp])
    · exact lt_max_of_lt_right (sub_lt_sub_right h1 1)
  exact (sq_lt_sq₀ hn (hn.trans h1.le)).mpr h1

theorem optimal_step (H : Valid p ℓ) (hne : h ≠ bestStep p ℓ) :
    rate p ℓ (bestStep p ℓ) < rate p ℓ h := by
  have hb := (bestStep_mem H).1
  have hp : 0 < bestStep p ℓ := zero_lt_one.trans_le hb
  by_cases hi : Interior p ℓ
  · rw [rate_interior hi hp,bestStep,dite_eq_left hi]
    rw [bestStep,dite_eq_left hi] at hne
    rcases le_or_gt h 0 with hh|hh
    · rw [rate,ite_eq_left hh,starStep,factor_crit _ (star_spec _).1.le]
      exact (sq_lt_sq₀ (rho_pos _ _).le (by linarith)).mpr
        ((rho_lt _ (star_spec _).1.le).trans_le (by linarith))
    rw [rate_interior hi hh]
    exact interior_optimal _ hne
  rw [rate,ite_eq_right hp.not_ge,dite_eq_right hi,bestStep,dite_eq_right hi]
  rw [bestStep,dite_eq_right hi] at hne
  rcases le_or_gt h 0 with hh|hh
  · rw [rate,ite_eq_left hh]
    have h1 := sc_min H (h:=0) (by have := H.hp;exact ne_of_lt (by positivity))
    rw [show scRate p 0=1 by norm_num [scRate]] at h1
    exact h1.trans_le (by nlinarith only [hh,sq_nonneg h])
  rw [rate,ite_eq_right hh.not_ge,dite_eq_right hi]
  exact sc_min H hne

theorem optimal_N (H : Valid p ℓ) (hne : h ≠ bestStep p ℓ) {N : ℕ} (hn : 0 < N) :
    rate p ℓ (bestStep p ℓ)^N < rate p ℓ h^N := by
  apply pow_lt_pow_left₀ (optimal_step H hne) _ hn.ne'
  unfold rate scRate
  split
  · positivity
  split <;> positivity

#print axioms optimal_N
end PL01.Family
