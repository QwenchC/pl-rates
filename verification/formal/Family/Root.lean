import Family.Phi
/-! A single positive root for all nondegenerate lower curvatures. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family
variable {κ : Param} {z v : ℝ}

lemma rational_small (z : ℝ) : Tendsto (fun v : ℝ => (v+z)/(1+v^2)) atTop (𝓝 0) := by
  have h : Tendsto (fun v : ℝ => v⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hh := (h.add ((h.pow 2).const_mul z)).div ((h.pow 2).const_add 1) (by norm_num)
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
  simp only [Pi.div_apply]
  field_simp
  ring

lemma F_infty (κ : Param) (hz : 0 ≤ z) : ∀ᶠ v in atTop, 0 < F κ z v := by
  have hk := κ.Kpos
  have h3 := tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop
  by_cases hm : κ.m=0
  · have hj : Tendsto J atTop (𝓝 (π/2)) := by
      unfold J
      simpa using h3.sub (rational_small 0)
    have h4 := (((hj.sub_const (J z)).div_const (2*κ.a))).sub (rational_small z)
    have hp : 0 < (π/2-J z)/(2*κ.a)-0 := by
      rw [sub_zero]
      exact div_pos (sub_pos.mpr ((sub_le_self _ (by positivity : 0 ≤ z/(1+z^2))).trans_lt
        (arctan_lt_pi_div_two _))) (mul_pos (by norm_num) κ.ha)
    simpa only [F,ite_eq_left hm] using h4.eventually_const_lt hp
  have h1 : Tendsto (fun v : ℝ => v/κ.K) atTop atTop := tendsto_id.atTop_div_const hk
  have h2 : Tendsto (target κ z) atTop atTop :=
    (tendsto_atTop_add_const_right _ (κ.m*z) tendsto_id).atTop_div_const κ.npos
  have h4 := (((((h3.comp h1).sub_const (arctan (z/κ.K))).const_mul κ.K).const_add
    (arctan z)).sub (h3.comp h2)).div_const κ.m
  have hp : 0 < (arctan z+κ.K*(π/2-arctan (z/κ.K))-π/2)/κ.m := by
    have hy := sub_pos.mpr (arctan_lt_pi_div_two (z/κ.K))
    rcases lt_or_gt_of_ne hm with hn|hn
    · have hl := Param.K_lt hn
      have hx := arctan_strictMono.monotone (le_div_iff₀ hk |>.mpr (mul_le_of_le_one_right hz hl.le))
      exact div_pos_of_neg_of_neg (by linarith only [hx,mul_lt_mul_of_pos_right hl hy]) hn
    · have hl := Param.K_gt hn
      have hx := arctan_strictMono.monotone (div_le_self hz hl.le)
      exact div_pos (by linarith only [hx,mul_lt_mul_of_pos_right hl hy]) hn
  simpa only [F,ite_eq_right hm,angle,Function.comp_apply] using h4.eventually_const_lt hp

lemma num_mono (κ : Param) (hz : 0 ≤ z) : StrictMonoOn (num κ z) (Ici 0) := by
  intro x hx y hy hxy
  have ha := κ.ha
  have hb := κ.bpos
  have h1 := (sq_lt_sq₀ hx hy).mpr hxy
  unfold num
  linarith only [mul_lt_mul_of_pos_left h1 (show 0 < 1+1/κ.a by positivity),
    mul_le_mul_of_nonneg_right hxy.le (show 0 ≤ 2*κ.b*z by positivity)]

lemma Fzero (κ : Param) : F κ 0 0=0 := by
  simp [F,J,target]

lemma F_neg (κ : Param) (hz : 0 ≤ z) (hv : 0 < v) (h : num κ z v ≤ 0) : F κ z v < 0 := by
  have hb := κ.bpos
  have ha : StrictAntiOn (F κ z) (Icc 0 v) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (F_cont _ _).continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(F_v κ z x).deriv,Fv]
    exact div_neg_of_neg_of_pos (((num_mono κ hz) hx.1.le hv.le hx.2).trans_le h)
      (mul_pos (by positivity) (den_pos ..))
  have hl := ha (left_mem_Icc.mpr hv.le) (right_mem_Icc.mpr hv.le) hv
  exact hl.trans_le (((F_anti κ 0).antitone hz).trans_eq (Fzero _))

lemma F_mono (κ : Param) (hz : 0 ≤ z) (hv : 0 < v) (h : 0 ≤ F κ z v) :
    StrictMonoOn (F κ z) (Ici v) := by
  have hp : 0 < num κ z v := lt_of_not_ge (fun he => not_lt.mpr h (F_neg κ hz hv he))
  have hb := κ.bpos
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (F_cont _ _).continuousOn
  intro x hx
  rw [interior_Ici,mem_Ioi] at hx
  rw [(F_v κ z x).deriv,Fv]
  exact div_pos (hp.trans (num_mono κ hz hv.le (hv.trans hx).le hx)) (mul_pos (by positivity) (den_pos ..))
theorem root_exists (κ : Param) (hz : 0 ≤ z) :
    ∃ v, 0 < v ∧ F κ z v = 0 := by
  have hnum : num κ 0 0 < 0 := by
    simpa [num] using (mul_pos κ.bpos κ.npos)
  have hcont : Continuous (num κ 0) := by unfold num;fun_prop
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), num κ 0 t < 0 :=
    mem_nhdsWithin_of_mem_nhds (hcont.continuousAt.eventually_lt continuousAt_const hnum)
  obtain ⟨c,hc,hcn⟩ := (Eventually.and (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin) hh).exists
  have hc : 0 < c := hc
  have hn := ((F_anti κ c).antitone hz).trans_lt (F_neg κ le_rfl hc hcn.le)
  obtain ⟨u,hu,hp⟩ := ((eventually_ge_atTop c).and (F_infty κ hz)).exists
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hu (F_cont κ z).continuousOn
    (show (0:ℝ) ∈ Icc (F κ z c) (F κ z u) from ⟨hn.le,hp.le⟩)
  exact ⟨x,hc.trans_le hx.1,h⟩

def root (κ : Param) (z : ℝ) : ℝ :=
  if h : 0 ≤ z then (root_exists κ h).choose else 0

lemma root_spec (κ : Param) (hz : 0 ≤ z) :
    0 < root κ z ∧ F κ z (root κ z) = 0 := by
  rw [root,dite_eq_left hz]
  exact (root_exists κ hz).choose_spec
lemma root_pos (κ : Param) (hz : 0 ≤ z) : 0 < root κ z := (root_spec κ hz).1
lemma root_eq (κ : Param) (hz : 0 ≤ z) : F κ z (root κ z) = 0 := (root_spec κ hz).2

lemma Fv_pos (κ : Param) (hz : 0 ≤ z) : 0 < Fv κ z (root κ z) := by
  have hb := κ.bpos
  apply div_pos _ (mul_pos (by positivity) (den_pos ..))
  exact lt_of_not_ge (fun h => (F_neg κ hz (root_pos κ hz) h).ne (root_eq κ hz))

lemma F_left (κ : Param) (hz : 0 ≤ z) (hv : 0 < v) (h : v < root κ z) :
    F κ z v < 0 := by
  by_contra! hn
  have h' := (F_mono κ hz hv hn) (mem_Ici.mpr le_rfl) h.le h
  exact (hn.trans_lt (h'.trans_eq (root_eq κ hz))).false
lemma F_right (κ : Param) (hz : 0 ≤ z) (h : root κ z < v) : 0 < F κ z v :=
  (root_eq κ hz).symm.trans_lt ((F_mono κ hz (root_pos κ hz) (root_eq κ hz).ge) (mem_Ici.mpr le_rfl) h.le h)

lemma root_lt_of_F (κ : Param) (hz : 0 ≤ z) (hv : 0 < v) (h : 0 < F κ z v) :
    root κ z < v := by
  by_contra! hl
  rcases hl.eq_or_lt with he|he
  · rw [he,root_eq κ hz] at h
    exact lt_irrefl _ h
  · exact not_lt.mpr h.le (F_left κ hz hv he)

lemma lt_root_of_F (κ : Param) (hz : 0 ≤ z) (h : F κ z v < 0) :
    v < root κ z := by
  by_contra! hl
  rcases hl.eq_or_lt with he|he
  · rw [← he,root_eq κ hz] at h
    exact lt_irrefl _ h
  · exact not_lt.mpr h.le (F_right κ hz he)

lemma F_diag (κ : Param) (hz : 0 < z) : F κ z z < 0 := by
  rw [F,angle_start]
  rcases lt_trichotomy κ.m 0 with hm|hm|hm
  · rw [ite_eq_right hm.ne]
    apply div_neg_of_pos_of_neg _ hm
    apply sub_pos.mpr
    apply arctan_strictMono
    rw [target,div_lt_iff₀ κ.npos,Param.n]
    linarith only [mul_neg_of_neg_of_pos hm hz]
  · rw [ite_eq_left hm,sub_self,zero_div,zero_sub]
    exact neg_neg_of_pos (by positivity)
  · rw [ite_eq_right hm.ne']
    apply div_neg_of_neg_of_pos _ hm
    apply sub_neg.mpr
    apply arctan_strictMono
    rw [target,lt_div_iff₀ κ.npos,Param.n]
    linarith only [mul_pos hm hz]

lemma root_gt (κ : Param) (hz : 0 ≤ z) : z < root κ z := by
  rcases hz.eq_or_lt with he|he
  · rw [← he];exact root_pos κ le_rfl
  · exact lt_root_of_F κ hz (F_diag κ he)

theorem root_unique (κ : Param) (hz : 0 ≤ z) (hv : z < v) (h : F κ z v = 0) :
    v = root κ z := by
  rcases lt_trichotomy v (root κ z) with hl|hl|hl
  · exact False.elim (ne_of_lt (F_left κ hz (hz.trans_lt hv) hl) h)
  · exact hl
  · exact False.elim ((ne_of_gt (F_right κ hz hl)) h)

theorem root_increasing (κ : Param) : StrictMonoOn (root κ) (Ici 0) := by
  intro z hz y hy h
  apply lt_root_of_F κ hy
  exact ((F_anti κ (root κ z)) h).trans_eq (root_eq κ hz)

theorem root_cont (κ : Param) : ContinuousOn (root κ) (Ici 0) := by
  intro z hz
  apply tendsto_order.mpr
  constructor
  · intro v hv
    rcases le_or_gt v 0 with h|h
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact h.trans_lt (root_pos κ hy)
    · have ht : ∀ᶠ y in 𝓝 z, F κ y v < 0 :=
        (F_cont_z κ v).continuousAt.eventually_lt continuousAt_const (F_left κ hz h hv)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ht] with y hy he
      exact lt_root_of_F κ hy he
  · intro v hv
    have ht : ∀ᶠ y in 𝓝 z, 0 < F κ y v :=
      continuousAt_const.eventually_lt (F_cont_z κ v).continuousAt (F_right κ hz hv)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ht] with y hy he
    exact root_lt_of_F κ hy ((root_pos κ hz).trans hv) he

lemma root_der (κ : Param) (hz : 0 < z) :
    HasDerivAt (root κ) (-Fz κ z (root κ z)/Fv κ z (root κ z)) z := by
  apply implicit_derivative (F_z κ z (root κ z)) (F_v κ) (Fv_cont κ)
    ((root_cont κ).continuousAt (Ici_mem_nhds hz)) _ (Fv_pos κ hz.le)
  filter_upwards [Ici_mem_nhds hz] with t ht
  exact root_eq κ ht
#print axioms root_der
end PL01.Family
