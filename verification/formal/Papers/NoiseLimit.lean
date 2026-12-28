import Papers.NoiseLoss
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

lemma fourth (hx : 0≤x) : (x^(1/4:ℝ))^4=x := by
  rw [one_div,show (4:ℝ)=(↑(4:ℕ):ℝ) by norm_num]
  exact Real.rpow_inv_natCast_pow hx (by decide)

lemma descending (hx : r₀≤x) (hy : x≤y) :
    L*y-g₀*y^4 ≤ L*x-g₀*x^4 := by
  have hp := gp
  have hn := rpos.trans_le hx
  have he := sub_nonneg.mpr hy
  have hh : L ≤ 4*g₀*x^3 := by
    rw [← cube]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rpos.le hx 3) (by positivity)
  have hf : 0 ≤ y^2+2*x*y+3*x^2 := by nlinarith only [sq_nonneg (y+x),sq_nonneg x]
  linear_combination (y-x)*hh+g₀*(y-x)^2*hf

theorem cut (hc : 0≤c) (hr : r₀≤r) (ht : (B-slope)*c≤g₀*r^4) :
    H c-c*slope≤L*r := by
  rw [sub_le_iff_le_add]
  apply H_bound hc
  intro A F
  unfold score
  rcases le_total A.root r with e|e
  · linear_combination loss F hc+mul_le_mul_of_nonneg_left e lp.le
  have ha := ap
  have hg := gp
  linear_combination descending hr e+ht+F.geocost+g₀*F.bound+2*a*F.extra+gain_le F hc

theorem cut_high (hc : 0≤c) (ht : g₀*r₀^4≤(B-slope)*c) :
    H c-c*slope≤L*(((B-slope)*c/g₀)^(1/4:ℝ)) := by
  have he : 0≤(B-slope)*c/g₀ :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr slope_top) hc) gp.le
  apply cut hc
  · apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (by positivity)
    rw [fourth he,le_div_iff₀ gp,mul_comm]
    exact ht
  rw [fourth he,mul_div_cancel₀ _ gp.ne']

def tailK := (r₀^4+B/g₀)^(1/4:ℝ)
lemma tail_bound (hc : 1≤c) : H c-c*slope≤L*(tailK*c^(1/4:ℝ)) := by
  have hb := add_pos mpos len
  have hg := gp
  have hk : 0≤r₀^4+B/g₀ := add_nonneg (by positivity) (div_pos hb hg).le
  have he := zero_le_one.trans hc
  apply cut he
  · have h : r₀≤ tailK := by
      unfold tailK
      apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (by positivity)
      rw [fourth hk]
      exact le_add_of_nonneg_right (div_pos hb hg).le
    exact h.trans (le_mul_of_one_le_right (rpos.le.trans h) (one_le_rpow hc (by norm_num)))
  rw [tailK,mul_pow,fourth hk,fourth he,← mul_assoc,mul_add,mul_div_cancel₀ _ hg.ne']
  have h : B-slope ≤ g₀*r₀^4+B := by
    linarith only [slope_pos,mul_nonneg hg.le (show 0≤r₀^4 by positivity)]
  exact mul_le_mul_of_nonneg_right h he

theorem asymptotic_slope : Tendsto (fun c : ℝ => H c/c) atTop (𝓝 slope) := by
  have ht : Tendsto (fun c : ℝ => slope+L*tailK*c^(-(3/4:ℝ))) atTop (𝓝 slope) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).const_mul
      (L*tailK)).const_add slope
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
    have h : 0≤C := div_nonneg (mul_pos (mul_pos (by norm_num) lp) rpos).le (by norm_num)
    rw [le_div_iff₀ hc]
    linarith only [h,lower hc.le]
  filter_upwards [eventually_ge_atTop (1:ℝ)] with c hc
  have hp := zero_lt_one.trans_le hc
  rw [show -(3/4:ℝ)=1/4-1 by norm_num,Real.rpow_sub_one hp.ne',div_le_iff₀ hp,add_mul,
    mul_assoc,div_mul_cancel₀ _ hp.ne']
  linarith only [tail_bound hc]

end PL01.Family.Coin.Noise
