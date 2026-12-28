import Papers.TransferBounds
/-! Comparisons needed for the three strict signs of §2. -/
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

lemma top_order :
    z*(1+L.diag z)≤L.top z ∧ 2*z*L.diag z≤(1+z^2)*L.top z ∧
    1+ℓ*z*L.top z≤L.diag z ∧ 2*z≤n ℓ z*L.top z := by
  obtain ⟨S,F,U,h1,h2,h3,h4⟩ := L.arc hz hu (x:=0) (y:=1)
    le_rfl zero_le_one (by norm_num)
  simp only [mul_zero,mul_one,zero_add] at h3 h4
  have hq := U.end_Q
  have hr := U.upper (by simp [Q,h1,h2,hz.le])
  have hp := U.end_P (right_mem_Icc.mpr (neg_lt_self hz).le)
  have hl := U.lower (by simp [P,h1,h2])
  simp only [Q,P,w,h1,h2,h3,h4] at hq hr hp hl
  refine ⟨by linarith only [hq],?_,by linarith only [hp],by linarith only [hl]⟩
  have hw := wpos (show |z|<1 from (abs_of_pos hz).trans_lt hu)
  unfold w at hw
  linarith only [mul_le_mul_of_nonneg_left hq hw.le,mul_le_mul_of_nonneg_left hr hz.le]

lemma bot_order : L.bot z≤p*z*(1+L.diag z) ∧
    (0≤ℓ → 1+ℓ*z^2≤n ℓ z*L.diag z) := by
  obtain ⟨S,F,U,h1,h2,h3,h4⟩ := L.arc hz hu (x:=1) (y:=0) zero_le_one le_rfl (by norm_num)
  simp only [mul_zero,mul_one,add_zero] at h3 h4
  have hq := U.end_T
  simp only [P,h1,h2,h3,h4] at hq
  refine ⟨by linarith only [hq],fun he => ?_⟩
  have hl := U.lower (by rw [P,h1,h2];nlinarith [mul_nonneg he hz.le])
  simp only [P,h1,h2,h3,n] at hl
  unfold n
  linarith only [hl]

lemma strict_top :
    2*z*L.diag z*w z < L.top z*(1-ℓ*z^4) := by
  have ht : |z|<1 := (abs_of_pos hz).trans_lt hu
  have h := mul_le_mul_of_nonneg_right (L.top_order hz hu).2.1 (wpos ht).le
  apply lt_of_le_of_lt h
  rw [mul_comm (1+z^2),mul_assoc]
  apply mul_lt_mul_of_pos_left _ (L.signs hz hu).2.1
  unfold w
  linarith only [mul_pos (sub_pos.mpr L.lt) (show 0<z^4 by positivity)]

lemma strict_bot :
    L.bot z*(1-ℓ*z^4) < 2*p*z*L.diag z*n ℓ z := by
  have ht : |z|<1 := (abs_of_pos hz).trans_lt hu
  have hh : 0<1-ℓ*z^4 := by
    have he : z^2<1 := by nlinarith
    rw [show z^4=(z^2)^2 by ring]
    exact npos L.lt ((abs_of_pos (by positivity : 0<z^2)).trans_lt he)
  have h0 := (L.signs hz hu).1
  rcases L.bot_order hz hu with ⟨h,hl⟩
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h hh.le)
  rw [mul_assoc,show 2*p*z*L.diag z*n ℓ z=p*z*(2*L.diag z*n ℓ z) by ring]
  apply mul_lt_mul_of_pos_left _ (mul_pos L.hp hz)
  rcases le_or_gt ℓ 0 with he|he
  · have hl' : 1-ℓ*z^4≤n ℓ z := by
      unfold n
      have hz2 : z^2<1 := by nlinarith
      linarith only [mul_nonpos_of_nonpos_of_nonneg he (mul_pos
        (show 0<z^2 by positivity) (sub_pos.mpr hz2)).le]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl' (by linarith : 0≤1+L.diag z))
    exact mul_lt_mul_of_pos_right (by linarith) (npos L.lt ht)
  have h1 : (1+L.diag z)*(1+ℓ*z^2)≤2*L.diag z := by
    have hh := hl he.le
    unfold n at hh
    linarith only [hh]
  have h2 : 1-ℓ*z^4 < (1+ℓ*z^2)*n ℓ z := by
    unfold n
    linarith only [mul_pos (mul_pos he (sub_pos.mpr L.lt)) (show 0<z^4 by positivity)]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left h2 (show 0<1+L.diag z by linarith))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (npos L.lt ht).le
end Frame
end PL01.Family.PG.Transfer
