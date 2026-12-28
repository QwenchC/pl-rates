import Papers.NoiseGap
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}
variable {R : Ray}

lemma slope_hi : slope ≤ 2906/100 := by
  refine csSup_le ⟨_,_,short_sample,rfl⟩ ?_
  rintro _ ⟨R,F,rfl⟩
  have h := angle_cost (j:=3/10) F (by norm_num)
  push_cast at h
  apply h.trans
  obtain ⟨ha,hx,hy⟩ := ranges
  let z := (3/10:ℝ)
  have hb : n*(1-a*z/(1+z)) ≤ 5715/1000 := by
    have hu : n ≤ 6829/1000 := by rw [n,Xsq];linarith only [ha.2]
    refine (mul_le_mul hu (show 1-a*z/(1+z)≤1-7071/10000*z/(1+z) by
      norm_num [z];linarith only [ha.1]) (by norm_num [z];linarith only [ha.2]) (by norm_num)).trans ?_
    norm_num [z]
  have hm : m≤13863/1000 := by linarith only [constants.2.2.1.2]
  have h₁ : √(m^2+(n*(1-a*z/(1+z)))^2) ≤ 14996/1000 := by
    rw [Real.sqrt_le_iff]
    have hl := mul_nonneg npos.le (show 0≤1-a*z/(1+z) by norm_num [z];linarith only [ha.2])
    exact ⟨by norm_num,by linarith only [pow_le_pow_left₀ hl hb 2,pow_le_pow_left₀ mpos.le hm 2]⟩
  have h₂ : √(Y^2+z^2*X^2)-Y ≤ 138/1000 := by
    have hr : √(Y^2+z^2*X^2) ≤ 2335/1000 := by
      rw [Real.sqrt_le_iff]
      unfold z
      exact ⟨by norm_num,by linarith only [Xsq,Ysq,ha.2]⟩
    linarith only [hr,hy.1]
  have h₃ : a*X/(1+z) ≤ 1423/1000 := by
    norm_num [z]
    linarith only [mul_le_mul ha.2 hx.2 xp.le (by norm_num)]
  have h₄ := mul_le_mul_of_nonneg_left h₂ (div_nonneg (mul_pos ap xp).le
    (show 0≤1+z by norm_num [z]))
  change m+√(m^2+(n*(1-a*z/(1+z)))^2)+a*X/(1+z)*(√(Y^2+z^2*X^2)-Y)≤_
  linarith only [hm,h₁,h₃,h₄]

lemma slope_lt : slope<B := by linarith only [slope_hi,constants.2.1.1]

end PL01.Family.Coin.Noise
