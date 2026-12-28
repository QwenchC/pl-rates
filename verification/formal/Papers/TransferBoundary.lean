import Papers.TransferCompare
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable (L : Frame p ℓ)
variable (hz : 0<z) (hu : z<1)
include hz hu

lemma regular : |z|<1 := (abs_of_pos hz).trans_lt hu

lemma strict_mixed :
    L.bot z*w z < p*L.top z*n ℓ z := by
  have ht := regular hz hu
  have hh : 0<1-ℓ*z^4 := by
    have he : z^2<1 := by nlinarith
    rw [show z^4=(z^2)^2 by ring]
    exact npos L.lt ((abs_of_pos (by positivity : 0<z^2)).trans_lt he)
  apply lt_of_mul_lt_mul_right _ hh.le
  linarith only [mul_lt_mul_of_pos_right (L.strict_top hz hu) (mul_pos L.hp (npos L.lt ht)),
    mul_lt_mul_of_pos_right (L.strict_bot hz hu) (wpos ht)]

lemma lower_integral {a : ℝ} (ha : 0<a) (hv : ∀ t∈Icc (-z) z, V ℓ t ≤ a) :
    2*z*(1-z^2/3) ≤ a*(R ℓ z*L.top z) := by
  obtain ⟨S,F,U,h1,h2,h3,h4⟩ := L.arc hz hu (x:=0) (y:=1) le_rfl zero_le_one (by norm_num)
  simp only [mul_zero,mul_one,zero_add] at h3
  let f (t : ℝ) := t-t^3/3
  have hf (v) : HasDerivAt f (1-v^2) v := by
    unfold f
    convert! ((hasDerivAt_id' v).sub (((hasDerivAt_id' v).pow 3).div_const 3)) using 1;ring
  have h := compare_derivs (g:=fun u => a*(R ℓ u*S u)) (g':=fun u => a*(gamma ℓ u*P ℓ S F u))
    (f:=f) (f':=fun u => 1-u^2) (neg_lt_self hz).le (fun _ _ => hf _)
    (fun _ e => (U.rsd (U.inside_arc e)).const_mul a) (by
      intro v e
      have hi := U.inside_arc e
      have hw := wp hi
      have hu' : W v ≤ 1 := by nlinarith [ws hi]
      have hP : 1≤P ℓ S F v := by simpa [P,h1,h2] using U.end_P e
      rw [← ws hi,sq,← mul_assoc]
      apply le_trans _ (le_mul_of_one_le_right (mul_pos ha (gp L.lt hi)).le hP)
      apply le_trans (mul_le_of_le_one_right hw.le hu')
      rw [gamma,← mul_div_assoc,le_div_iff₀ (vp L.lt hi)]
      nlinarith [hv v e])
  rw [h3,h1] at h
  unfold f at h
  linarith only [h]

lemma lower_bound : z*(1-z^2/3) ≤ R ℓ z*L.top z := by
  have hv (t) (h : t∈Icc (-z) z) : V ℓ t≤2 := by
    have ht := (abs_le.mpr h).trans_lt hu
    have he := vs L.lt ht
    have hw := wpos ht
    unfold w at hw
    nlinarith [mul_le_mul_of_nonneg_right L.hl (sq_nonneg t)]
  linarith only [L.lower_integral hz hu (by norm_num : (0:ℝ)<2) hv]

lemma lower_negative (hℓ : ℓ≤0) :
    4*z≤3*n ℓ z*W z*L.top z := by
  have hi := regular hz hu
  have hv (t) (h : t∈Icc (-z) z) : V ℓ t≤V ℓ z := by
    apply sqrt_le_sqrt
    unfold n
    exact sub_le_sub_left (mul_le_mul_of_nonpos_left (by nlinarith [h.1,h.2]) hℓ) _
  have h := L.lower_integral hz hu (vp L.lt hi) hv
  rw [R] at h
  rw [show n ℓ z=V ℓ z^2 from (vs L.lt hi).symm]
  have hw := wpos hi
  unfold w at hw
  linarith only [h,mul_pos hz hw]
end Frame
end PL01.Family.PG.Transfer
