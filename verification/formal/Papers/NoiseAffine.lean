import Papers.NoiseIdeal
import Papers.NoiseConcave
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

lemma paid : (1-a)*S=L*r₀/4 := by
  rw [S,← cube,g₀]
  ring

lemma max_disk : m*u₀+n*x₀=length := by
  rw [u₀,x₀]
  have hp := len
  field_simp
  linarith only [lensq]

lemma ideal_value (c : ℝ) : score c (ideal c)=C+c*B := by
  simp only [score,gain,ideal,C,B,paid]
  linear_combination c*max_disk

theorem affine (hc : 0≤c) (hh : bill c ≤ (1-a)*S/2) : H c=C+c*B :=
  le_antisymm (H_le hc) ((ideal_value c).symm.trans_le (score_le (ideal_ok hc hh) hc))

theorem at_zero : H 0=C := by
  have h : bill 0≤(1-a)*S/2 := by
    simp only [bill,zero_mul]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr au.le) spos.le) (by norm_num)
  simpa using affine le_rfl h

lemma top_idle (hc : 0≤c) : C+2*m*c ≤ H c := by
  simpa only [at_zero,zero_add] using increase (d:=c) le_rfl hc

theorem H_lipschitz (hc : 0≤c) (hcd : c≤d) : H d-H c ≤ (d-c)*B := by
  have hd := hc.trans hcd
  rcases hd.eq_or_lt with e|e
  · rw [← e, show c=0 by linarith only [hc,hcd,e]]
    simp
  have hw := concave.2 (show (0:ℝ)∈Ici (0:ℝ) from mem_Ici.mpr le_rfl) (show d∈Ici (0:ℝ) from hd)
    (show 0≤1-c/d from sub_nonneg.mpr ((div_le_one e).mpr hcd))
    (div_nonneg hc hd) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,div_mul_cancel₀ _ e.ne',at_zero] at hw
  have h := mul_le_mul_of_nonneg_right hw hd
  field_simp at h
  apply le_of_mul_le_mul_right _ e
  have hv := sub_nonneg.mpr hcd
  linear_combination h+(d-c)*H_le hd

end PL01.Family.Coin.Noise
