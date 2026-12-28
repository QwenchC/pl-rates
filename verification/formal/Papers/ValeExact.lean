import Papers.ValeSeed
open Real Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Ladder
variable {p ε η b c d q r s t x y z u v w : ℝ}

lemma ratio_eq (hs : 0< s) : ratio s=s^3/(1+s^3) := by
  rw [ratio,mul_pow,sq_sqrt hs.le,←pow_succ]
lemma ratio_pos (hs : 0< s) : 0<ratio s := by rw [ratio_eq hs];positivity
lemma ratio_le (hs : 0< s) : ratio s≤ s^3 := by
  rw [ratio_eq hs]
  exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))
lemma ratio_small : Tendsto ratio (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
  have h : ContinuousAt (fun s : ℝ => s^3/(1+s^3)) 0 := by fun_prop (disch:=norm_num)
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.mono self_mem_nhdsWithin fun s hs => ratio_pos hs⟩
  have ht := h.continuousWithinAt (s:=Ioi 0) |>.tendsto
  simp only [zero_pow (by decide : 3≠0),zero_div] at ht
  exact ht.congr' (Eventually.mono self_mem_nhdsWithin fun s hs => (ratio_eq hs).symm)

lemma power_eq (hs : 0< s) : (ratio s)^(5/3:ℝ)=s^5/(1+s^3)^(5/3:ℝ) := by
  rw [ratio_eq hs,Real.div_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul hs.le]
  norm_num

theorem negligible (hy : y<C) :
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ ε≥0,y*s^2≤K-game s ε := by
  obtain ⟨d,hd,he⟩ := seed_rate.exists_nonneg
  have hc : ContinuousAt (fun s : ℝ => (y+d*s)*(1+s^3)^(5/3:ℝ)) 0 := by
    fun_prop (disch:=norm_num)
  have hv := hc.eventually (gt_mem_nhds (show (y+d*0)*(1+(0:ℝ)^3)^(5/3:ℝ)<C by simpa using hy))
  filter_upwards [ratio_small.eventually he.bound,hv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with s ht hx hs ε hε
  have hp := mem_Ioi.mp hs
  have hh := exact_lower (ratio_pos hp) hε
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (ratio s))] at ht
  have h₁ := (abs_le.mp ht).1
  have h₂ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (ratio_pos hp).le (ratio_le hp) 2) hd
  have h₃ := mul_le_mul_of_nonneg_left (ratio_le hp) Growth.Kp.le
  have h₄ : y*s^5+d*s^6≤C*(ratio s)^(5/3:ℝ) := by
    rw [power_eq hp,←mul_div_assoc,le_div_iff₀ (by positivity)]
    change (y+d*s)*(1+s^3)^(5/3:ℝ)<C at hx
    linarith only [mul_le_mul_of_nonneg_right hx.le (pow_nonneg hp.le 5)]
  rw [game,mul_pow,sq_sqrt hp.le,←pow_succ,le_sub_iff_add_le,←le_sub_iff_add_le',
    div_le_iff₀ (by positivity)]
  linear_combination hh+h₁+h₂+h₃+h₄

end PL01.Family.Coin.Noise.OracleGame
