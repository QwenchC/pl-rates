import Papers.FixedGeometric
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

lemma ratio_decay (hr : 0 < r) (h : 1 ≤ 4^(j+1)*r^β) (n : ℕ) :
    ratio n^j ≤ 4*r^(β*power n) := by
  have hp : 0 < 2*(den n+1) := by positivity
  apply le_of_pow_le_pow_left₀ hp.ne' (by positivity)
  rw [mul_pow,←Real.rpow_mul_natCast hr.le,
    show β*power n*((2*(den n+1):ℕ):ℝ)=β by
      unfold power;push_cast;field_simp]
  have hh : (4:ℝ) ≤ 4^(2*(den n+1)) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) (show 1 ≤ 2*(den n+1) from hp)
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (by positivity))
  rw [pow_succ] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<4^j)
  linarith only [h,halves n j]

lemma root_decay (hr : 0<r) (hu : r ≤ 1) (hβ : 0 ≤ β) (hc : 0 ≤ c) (h : 4^j*r^β ≤ 1)
    (he : e ≤ c*r^β) (n : ℕ) : √(2*(2^j*e)) ≤ √(2*c)*r^(β*power n) := by
  have hh : 2^j*r^β ≤ r^(β/2) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
    rw [mul_pow,←pow_mul,Nat.mul_comm, pow_mul,show (2:ℝ)^2=4 by norm_num,
      ←Real.rpow_mul_natCast hr.le (β/2),show β/2*((2:ℕ):ℝ)=β by norm_num]
    linarith only [mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hr.le β)]
  have hs : r^(β/2) ≤ (r^(β*power n))^2 := by
    rw [←Real.rpow_mul_natCast hr.le]
    apply Real.rpow_le_rpow_of_exponent_ge hr hu
    norm_num
    linarith only [mul_le_mul_of_nonneg_left (power_range n).2 hβ]
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow,sq_sqrt (by positivity)]
  exact ⟨by positivity,by linarith only [
    mul_le_mul_of_nonneg_left (hh.trans hs) hc,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^j)]⟩

end Coin.Fixed
end PL01.Family
