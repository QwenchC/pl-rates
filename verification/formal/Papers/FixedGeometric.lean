import Papers.FixedMesh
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

lemma halve (n : ℕ) : 2*ratio n^(den n+1) ≤ 1 := by
  have hn := den_pos n
  have hu : 0 < (den n:ℝ) := by linarith
  have hv : 0 < (den n:ℝ)⁻¹ := by positivity
  have hh := one_add_mul_le_pow (by linarith : -2 ≤ (den n:ℝ)⁻¹) (den n)
  rw [mul_inv_cancel₀ hu.ne'] at hh
  have he : 1+(den n:ℝ)⁻¹=(ratio n)⁻¹ := by
    rw [ratio,inv_div]
    field_simp
    ring
  have hp := (ratio_mid n).1
  rw [he,inv_pow,←one_div,le_div_iff₀ (by positivity)] at hh
  rw [pow_succ]
  linarith only [hh,mul_le_of_le_one_right (by positivity : 0 ≤ ratio n^den n) (ratio_mid n).2.le]

lemma halves (n j : ℕ) : 4^j*(ratio n^j)^(2*(den n+1)) ≤ 1 := by
  have hp := (ratio_mid n).1
  have hu : 4*ratio n^(2*(den n+1)) ≤ 1 := by
    rw [Nat.mul_comm,pow_mul]
    linarith only [pow_le_pow_left₀ (by positivity) (halve n) 2]
  rw [←pow_mul,Nat.mul_comm j,pow_mul,←mul_pow]
  exact pow_le_one₀ (by positivity) hu

lemma balance (hu : u ≤ 1) (hk : 1 ≤ 4^k*u) :
    ∃ j ≤ k, 4^j*u ≤ 1 ∧ 1 ≤ 4^(j+1)*u := by
  induction k with
  | zero =>
    simp only [pow_zero,one_mul] at hk
    exact ⟨0,le_rfl,by simpa using hu,by norm_num; linarith⟩
  | succ k ih =>
    rcases le_total 1 (4^k*u) with h|h
    · obtain ⟨j,hj,hx⟩ := ih h
      exact ⟨j,by omega,hx⟩
    exact ⟨k,by omega,h,hk⟩

lemma choose_mark (hr : 0 < r) (hu : r ≤ 1) (hβ : β ∈ Icc (0:ℝ) 1)
    (hk : 1/2^k ≤ r) : ∃ j ≤ k, 4^j*r^β ≤ 1 ∧ 1 ≤ 4^(j+1)*r^β := by
  have hv : r ≤ r^β := by simpa using Real.rpow_le_rpow_of_exponent_ge hr hu hβ.2
  apply balance (Real.rpow_le_one hr.le hu hβ.1)
  rw [mul_comm,←div_le_iff₀ (by positivity)]
  exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num)
    (by norm_num : (2:ℝ)≤4) k)).trans (hk.trans hv)

end Coin.Fixed
end PL01.Family
