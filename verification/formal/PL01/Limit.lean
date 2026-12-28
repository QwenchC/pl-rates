import PL01.Radii
/-! The right threshold and the large-z limit via comparison with fixed rays v=z/q. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01
variable {a q z : ℝ}

def boundary (a : ℝ) := √(1/4+1/A a)-1/2

lemma boundary_pos (ha : 0 < a) : 0 < boundary a := by
  have hA := apos ha
  rw [boundary,sub_pos]
  apply (sq_lt_sq₀ (by norm_num) (by positivity)).mp
  rw [sq_sqrt (by positivity)]
  linarith only [show 0 < 1/A a by positivity]

lemma boundary_lt (ha : 0 < a) : boundary a < 1 := by
  have hA := apos ha
  rw [boundary,sub_lt_iff_lt_add]
  apply (sq_lt_sq₀ (by positivity) (by norm_num)).mp
  rw [sq_sqrt (by positivity)]
  field_simp
  unfold A
  linarith

lemma boundary_eq (ha : 0 < a) : A a*boundary a*(1+boundary a)=1 := by
  have hA := apos ha
  have h := sq_sqrt (show 0 ≤ 1/4+1/A a by positivity)
  unfold boundary
  have hh := congrArg (fun x => A a*x) h
  simp only [mul_add,mul_div_cancel₀ _ hA.ne'] at hh
  linarith only [hh]

lemma boundary_cmp (ha : 0 < a) (hq : 0 ≤ q) :
    boundary a ≤ q ↔ 1 ≤ A a*q*(1+q) := by
  nth_rw 1 [← boundary_eq ha]
  have hA := apos ha
  have hb := boundary_pos ha
  constructor
  · intro h
    gcongr
  · intro h
    by_contra! hl
    linarith only [h,mul_pos (mul_pos hA (sub_pos.mpr hl)) (show 0 < 1+boundary a+q by positivity)]

lemma atan_ray (c : ℝ) : Tendsto (fun z : ℝ => z*arctan (c/z)) atTop (𝓝 c) := by
  have h := (dslope_limit (hasDerivAt_arctan 0)).comp
    (tendsto_id.const_div_atTop c : Tendsto (fun z : ℝ => c/z) atTop (𝓝 0))
  have h1 := h.const_mul c
  norm_num at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  have h2 := sub_smul_dslope arctan 0 (c/z)
  rw [smul_eq_mul,sub_zero,arctan_zero,sub_zero] at h2
  change c*dslope arctan 0 (c/z) = _
  rw [← h2]
  field_simp

def rayLimit (a q : ℝ) := b a*(1-q)-2/(2+q)

lemma ray_rewrite (ha : 0 < a) (hq : 0 < q) (hz : 0 < z) :
    F a z (z/q) = K a*(arctan (K a/z)-arctan (K a*q/z))-
      arctan (1/z)+arctan ((q/(2+q))/z) := by
  have hk := Kpos ha
  have he : K a/z = (z/K a)⁻¹ := by field_simp
  have he' : K a*q/z = (z/q/K a)⁻¹ := by field_simp
  have he'' : q/(2+q)/z = (2*(z/q)+z)⁻¹ := by field_simp
  rw [he,he',he'',one_div,arctan_inv_of_pos (by positivity),
    arctan_inv_of_pos (by positivity),arctan_inv_of_pos (by positivity),
    arctan_inv_of_pos (by positivity),F,angle]
  ring

lemma ray_limit (ha : 0 < a) (hq : 0 < q) :
    Tendsto (fun z : ℝ => z*F a z (z/q)) atTop (𝓝 (rayLimit a q)) := by
  have h := ((((atan_ray (K a)).sub (atan_ray (K a*q))).const_mul (K a)).sub
    (atan_ray 1)).add (atan_ray (q/(2+q)))
  have he : K a*(K a-K a*q)-1+q/(2+q) = rayLimit a q := by
    rw [rayLimit,← Ksq ha]
    field_simp
    ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  rw [ray_rewrite ha hq hz]
  ring

lemma ray_sign (ha : 0 < a) (hq : 0 < q) :
    a*(2+q)*rayLimit a q = 1-A a*q*(1+q) := by
  unfold rayLimit b A
  field_simp
  ring

lemma root_inverse_limit (ha : 0 < a) :
    Tendsto (fun z : ℝ => z/root a z) atTop (𝓝 (boundary a)) := by
  have ha' := apos ha
  have hb := boundary_pos ha
  apply tendsto_order.mpr
  constructor
  · intro q hq
    rcases le_or_gt q 0 with hl|hl
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
      exact hl.trans_lt (div_pos hz (root_pos ha hz.le))
    have h1 := lt_of_not_ge (mt (boundary_cmp ha hl.le).mpr hq.not_ge)
    have h2 : 0 < rayLimit a q := by
      apply pos_of_mul_pos_right _ (show 0 ≤ a*(2+q) by positivity)
      rw [ray_sign ha hl]
      exact sub_pos.mpr h1
    filter_upwards [eventually_gt_atTop (0:ℝ),(ray_limit ha hl).eventually_const_lt h2] with z hz h
    have hx := root_lt_of_F ha hz.le (div_pos hz hl) (pos_of_mul_pos_right h hz.le)
    rw [lt_div_iff₀ (root_pos ha hz.le),mul_comm]
    exact (lt_div_iff₀ hl).mp hx
  · intro q hq
    have hp := hb.trans hq
    have h1 : 1 < A a*q*(1+q) := by
      linarith only [boundary_eq ha, mul_pos (mul_pos ha' (sub_pos.mpr hq))
        (show 0 < 1+q+boundary a by positivity)]
    have h2 : rayLimit a q < 0 := by
      apply neg_of_mul_neg_right _ (show 0 ≤ a*(2+q) by positivity)
      rw [ray_sign ha hp]
      exact sub_neg.mpr h1
    filter_upwards [eventually_gt_atTop (0:ℝ),(ray_limit ha hp).eventually_lt_const h2] with z hz h
    have hx := lt_root_of_F ha hz.le (neg_of_mul_neg_right h hz.le)
    rw [div_lt_iff₀ (root_pos ha hz.le),mul_comm]
    exact (div_lt_iff₀ hp).mp hx

lemma root_inf (ha : 0 < a) : Tendsto (root a) atTop atTop :=
  tendsto_atTop_mono' _ (eventually_atTop.mpr ⟨0,fun _ h => (root_gt ha h).le⟩) tendsto_id

lemma rho_limit (ha : 0 < a) : Tendsto (rho a) atTop (𝓝 (boundary a)) := by
  have hx := root_inverse_limit ha
  have hh : Tendsto (fun z => (root a z)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (root_inf ha)
  have h₁ := (hh.pow 2).const_mul (b a)
  have h₂ := ((h₁.add (hx.pow 2)).div (h₁.add_const 1) (by norm_num)).sqrt
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add,
    div_one,sqrt_sq (boundary_pos ha).le] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  have hv := root_pos ha hz.le
  have hb := bpos ha
  have hp := rho_pos ha z
  rw [← Real.sqrt_sq hp.le]
  congr 1
  simp only [Pi.div_apply]
  rw [rho,ratio_sq ha]
  field_simp

lemma M_limit (ha : 0 < a) :
    Tendsto (fun z => M (2*root a z+z)/M z) atTop (𝓝 ((2+boundary a)/boundary a)) := by
  have hq := boundary_pos ha
  have hx := root_inverse_limit ha
  have hh : Tendsto (fun z => (root a z)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (root_inf ha)
  have h := (((hh.pow 2).add ((hx.const_add 2).pow 2)).div
    ((hh.pow 2).add (hx.pow 2)) (by positivity)).sqrt
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add,← div_pow,
    sqrt_sq (show 0 ≤ (2+boundary a)/boundary a by positivity)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  have hv := root_pos ha hz.le
  have hp := div_pos (Mpos (2*root a z+z)) (Mpos z)
  rw [← Real.sqrt_sq hp.le]
  congr 1
  simp only [Pi.div_apply]
  rw [div_pow (M _),Msq,Msq]
  field_simp

theorem critical_limit (ha : 0 < a) : Tendsto (critical a) atTop (𝓝 (boundary a)) := by
  have h := ((rho_limit ha).mul (M_limit ha)).sub_const 2
  rw [mul_div_cancel₀ _ (boundary_pos ha).ne',add_sub_cancel_left] at h
  unfold critical
  simpa only [mul_div_assoc] using h

theorem critical_lt_one (ha : 0 < a) (hz : 0 ≤ z) : critical a z < 1 := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop z).and
    ((critical_limit ha).eventually_lt_const (boundary_lt ha))).exists
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc' hx
    ((critical_cont ha).mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hz))) ⟨hx'.le,h⟩
  exact critical_ne_one ha (hz.trans hu.1) hu'

#print axioms critical_limit
end PL01
