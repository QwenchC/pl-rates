import Family.Ray
/-! The two boundary limits. -/
open Set Filter Real
open scoped Topology
noncomputable section
namespace PL01.Family

lemma root_inverse_limit (κ : Param) :
    Tendsto (fun z : ℝ => z/root κ z) atTop (𝓝 (boundary κ)) := by
  have ha := κ.ha
  have hb := boundary_pos κ
  apply tendsto_order.mpr
  constructor
  · intro q hq
    rcases le_or_gt q 0 with hl|hl
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
      exact hl.trans_lt (div_pos hz (root_pos κ hz.le))
    have hk := k_before κ hl hq
    have h1 := ((poly_mono κ) hl.le hb.le hq).trans_eq (boundary_eq κ)
    have h2 : 0 < rayLimit κ q := div_pos (sub_pos.mpr h1) (mul_pos ha hk)
    filter_upwards [eventually_gt_atTop (0:ℝ),(ray_limit κ hl hk).eventually_const_lt h2] with z hz h
    have hx := root_lt_of_F κ hz.le (div_pos hz hl) (pos_of_mul_pos_right h hz.le)
    rw [lt_div_iff₀ (root_pos κ hz.le),mul_comm]
    exact (lt_div_iff₀ hl).mp hx
  · intro q hq
    have hp := hb.trans hq
    rcases le_or_gt (1+κ.m*q) 0 with hk|hk
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
      have hm : κ.m < 0 := by
        by_contra! hn
        linarith only [hk,mul_nonneg hn hp.le]
      have h1 := mul_pos κ.npos (tau_pos κ hz.le)
      rw [tau,target_mul] at h1
      rw [div_lt_iff₀ (root_pos κ hz.le)]
      by_contra! hn
      linarith only [h1,mul_le_mul_of_nonpos_left hn hm.le,
        mul_le_mul_of_nonneg_right hk (root_pos κ hz.le).le]
    have h1 := (boundary_eq κ).symm.trans_lt ((poly_mono κ) hb.le hp.le hq)
    have h2 : rayLimit κ q < 0 := div_neg_of_neg_of_pos (sub_neg.mpr h1) (mul_pos ha hk)
    filter_upwards [eventually_gt_atTop (0:ℝ),(ray_limit κ hp hk).eventually_lt_const h2] with z hz h
    have hx := lt_root_of_F κ hz.le (neg_of_mul_neg_right h hz.le)
    rw [div_lt_iff₀ (root_pos κ hz.le),mul_comm]
    exact (div_lt_iff₀ hp).mp hx

lemma root_inf (κ : Param) : Tendsto (root κ) atTop atTop :=
  tendsto_atTop_mono' _ (eventually_atTop.mpr ⟨0,fun _ h => (root_gt κ h).le⟩) tendsto_id

lemma rho_limit (κ : Param) : Tendsto (rho κ) atTop (𝓝 (boundary κ)) := by
  have hx := root_inverse_limit κ
  have hh : Tendsto (fun z => (root κ z)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (root_inf κ)
  have h₁ := (hh.pow 2).const_mul (κ.b)
  have h₂ := ((h₁.add (hx.pow 2)).div (h₁.add_const 1) (by norm_num)).sqrt
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add,
    div_one,sqrt_sq (boundary_pos κ).le] at h₂
  refine h₂.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  have hv := root_pos κ hz.le
  have hb := κ.bpos
  have hp := rho_pos κ z
  rw [← Real.sqrt_sq hp.le]
  congr 1
  simp only [Pi.div_apply]
  rw [rho,ratio_sq κ]
  field_simp

lemma critK_sq (κ : Param) (z : ℝ) :
    (critK κ z)^2 = (rho κ z)^2 * den κ z (root κ z)/(1+z^2) := by
  rw [critK,div_pow,mul_pow,mul_pow,Msq,Msq,tau,← target_sq]
  ring

lemma critK_limit (κ : Param) : Tendsto (critK κ) atTop (𝓝 (1+κ.m*boundary κ)) := by
  have hq := boundary_pos κ
  have hx := root_inverse_limit κ
  have hh : Tendsto (fun z => (root κ z)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (root_inf κ)
  have h1 := ((hh.pow 2).const_mul (κ.n^2)).add (((hx.const_mul κ.m).const_add 1).pow 2)
  have h := (((rho_limit κ).pow 2 |>.mul h1).div
    ((hh.pow 2).add (hx.pow 2)) (by positivity)).sqrt
  rw [show √(boundary κ^2*(κ.n^2*(0:ℝ)^2+(1+κ.m*boundary κ)^2)/(0^2+boundary κ^2)) =
    1+κ.m*boundary κ by
      norm_num [mul_div_cancel_left₀ _ (pow_ne_zero 2 hq.ne'),sqrt_sq (boundary_k κ).le]] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  have hv := root_pos κ hz.le
  rw [← Real.sqrt_sq (critK_pos κ z).le]
  congr 1
  simp only [Pi.div_apply]
  rw [critK_sq,den]
  field_simp

lemma convexD_limit (κ : Param) :
    Tendsto (fun z => convexD κ z (root κ z)) atTop (𝓝 (boundary κ)) := by
  have hx := root_inverse_limit κ
  have hh : Tendsto (fun z => (root κ z)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (root_inf κ)
  have hi : Tendsto (fun z : ℝ => 1/(1+z^2)) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _ |>.comp (tendsto_atTop_add_const_left _ _
      (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)))
  have h1 := ((hi.sub (hi.comp (root_inf κ))).div_const (2*κ.a)).add
    ((hx.sub (hh.pow 2)).div ((hh.pow 2).add_const 1) (by norm_num))
  norm_num at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  have hv := root_pos κ hz.le
  unfold convexD
  field_simp

theorem critical_limit (κ : Param) : Tendsto (critical κ) atTop (𝓝 (boundary κ)) := by
  unfold critical
  by_cases hm : κ.m=0
  · simp only [ite_eq_left hm]
    exact convexD_limit _
  simp only [ite_eq_right hm]
  simpa only [add_sub_cancel_left,mul_div_cancel_left₀ _ hm] using
    ((critK_limit κ).sub_const 1).div_const κ.m

#print axioms critical_limit
end PL01.Family
