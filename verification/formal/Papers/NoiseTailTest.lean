import Papers.NoiseFloor
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {R : Ray}

lemma x_bound (F : Short R) (hv : 2898/100 ≤ R.val) : R.x≤55/100 := by
  by_contra! h
  have hc : R.fee < 34/100 := by linarith only [hv,F.gain,constants.2.1.2]
  obtain ⟨ha,hx,hy⟩ := ranges
  have hr : √(Y^2+(1/2:ℝ)^2*X^2) ≤ 256/100 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith only [Xsq,Ysq,ha.2]⟩
  have hg : 35/100 ≤ Y+1/2*R.x*X-√(Y^2+(1/2:ℝ)^2*X^2) := by
    linarith only [hy.1,hr,mul_le_mul h.le hx.1 (by norm_num) (by linarith only [h])]
  have hX : 7071/10000*(2613/1000) ≤ a*X := mul_le_mul ha.1 hx.1 (by norm_num) ap.le
  have hD := mul_le_mul hX hg (by norm_num) (mul_pos ap xp).le
  have hi : (1/2:ℚ)∈Ioc (0:ℚ) 1 := by norm_num
  have ht := F.goal _ hi
  have he := F.far _ hi
  unfold Target at ht
  unfold Cross Ray.far at he
  norm_num at ht he
  have hb : β≤1 := by rw [β];linarith only [au]
  linarith only [ht,he,hc,hD,(F.pos _ hi).1,(F.pos _ hi).2.2,
    mul_le_mul_of_nonneg_right hb (sq_nonneg (R.row (1/2)).r)]

lemma away (hx : x≤55/100) (hj : 1≤z) :
    Y+z*x*X-√(Y^2+z^2*X^2) ≤ Y+x*X-√(Y^2+X^2) := by
  let l := √(Y^2+X^2)
  let w := √(Y^2+z^2*X^2)
  have hl : 0<l := sqrt_pos.mpr (add_pos (sq_pos_of_pos yp) (sq_pos_of_pos xp))
  have he : l^2=Y^2+X^2 := sq_sqrt (by positivity)
  have hf : w^2=Y^2+z^2*X^2 := sq_sqrt (by positivity)
  have hg : Y^2+z*X^2 ≤ l*w := by
    have hw : 0≤w := sqrt_nonneg _
    apply le_of_sq_le_sq _ (mul_nonneg hl.le hw)
    rw [mul_pow,he,hf]
    linear_combination sq_nonneg (X*Y*(z-1))
  have hp : x*l ≤ X := by
    refine (mul_le_mul_of_nonneg_right hx hl.le).trans (le_of_sq_le_sq ?_ xp.le)
    rw [mul_pow,he]
    linarith only [Xsq,Ysq,ap]
  have hq := sub_nonneg.mpr hj
  have hX := xp
  change Y+z*x*X-w ≤ Y+x*X-l
  apply le_of_mul_le_mul_right _ hl
  linear_combination hg+he+(z-1)*X*hp

end PL01.Family.Coin.Noise
