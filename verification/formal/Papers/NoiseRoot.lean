import Papers.NoiseModel
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

lemma cube : 4*g₀*r₀^3=L := by
  have hp := gp
  have hl := lp
  rw [r₀,one_div,show (3:ℝ)=(↑(3:ℕ):ℝ) by norm_num,
    Real.rpow_inv_natCast_pow (by positivity) (by decide)]
  field_simp

lemma d_zero : r₀^2=(W*(1+a)*L)^(2/3:ℝ) := by
  have hp := gp
  have hl := lp
  have hw := wp
  have he : L/(4*g₀)=W*(1+a)*L := by
    have := ap
    rw [div_eq_iff (by positivity),g_eq,β,κ,M]
    field_simp
  rw [r₀,he,← Real.rpow_mul_natCast (by have := ap;positivity)]
  norm_num

lemma tangent (x : ℝ) : L*x-g₀*x^4 ≤ C := by
  have hg := gp
  unfold C
  have u : 0 ≤ x^2+2*r₀*x+3*r₀^2 := by nlinarith only [sq_nonneg (x+r₀),sq_nonneg r₀]
  linear_combination g₀*(x-r₀)^2*u+(3*r₀/4-x)*cube

lemma disk_le (hu : x^2+y^2≤c^2) (hc : 0≤c) : m*x+n*y≤length*c := by
  apply le_of_sq_le_sq _ (mul_nonneg len.le hc)
  rw [mul_pow,length,sq_sqrt (by positivity)]
  linear_combination (m^2+n^2)*hu+sq_nonneg (m*y-n*x)

lemma gain_le (F : Valid c A) (hc : 0≤c) : gain c A≤c*B := by
  unfold gain B
  linarith only [disk_le F.disk hc]

end PL01.Family.Coin.Noise
