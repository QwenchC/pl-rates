import Papers.TrailValues
open Real Set Filter
noncomputable section
namespace PL01.Family.Coin.Trails

open Seeds

lemma ratio_cube : (C₂/C₃)^3=2/(1+a₀) := by
  have h : 1+a₀=a₀*W a₀ := by unfold W; linarith only [a_sq]
  have hp := k₃pos
  have ha := a_pos
  have hw := W_pos
  rw [h, C₂,C₃, div_pow, mul_pow, mul_pow (3/2*a₀*W a₀^2), ←pow_mul, ←pow_mul K₃,
    show (2:ℕ)*3=3*2 by rfl, pow_mul, pow_mul K₃,k₂cube,k₃cube]
  field_simp
  ring

theorem ratio : C₂/C₃=root3 (2/(1+a₀)) ∧ C₃<C₂ := by
  have ha := a_pos
  have hv : a₀ < 1 := by nlinarith only [a_sq]
  have hw : 1<2/(1+a₀) := (one_lt_div (by positivity)).mpr (by linarith)
  have hl : 1 < C₂/C₃ := by
    apply lt_of_pow_lt_pow_left₀ 3 (by exact div_nonneg C₂pos.le C₃pos.le)
    rw [one_pow,ratio_cube]
    exact hw
  refine ⟨?_,(one_lt_div C₃pos).mp hl⟩
  rw [←ratio_cube,root3,←Real.rpow_natCast_mul (by linarith only [hl] : 0 ≤ C₂/C₃)]
  norm_num

end PL01.Family.Coin.Trails
