import PL01.Global
import PL01.NotAttained

/-! Regularity obstruction in the original scale. -/
open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L μ γ f₀ : ℝ} {f : E → ℝ} {g : E → E} {x : E}

def Middle (L μ γ : ℝ) := 1 < γ*L ∧ γ*L < 1+boundary (μ/L/(1-μ/L))

theorem strict_global (h : Valid L μ γ) (hm : Middle L μ γ) (B : Objective f g L μ f₀)
    (hx : f₀ < f x) (hd : DifferentiableAt ℝ g x) {N : ℕ} (hN : 0 < N) :
    f ((gd γ g)^[N] x)-f₀ < rate (μ/L) (γ*L)^N*(f x-f₀) := by
  have hL := h.pos
  have hp := div_pos h.1 hL
  have hp' := (div_lt_one hL).mpr h.2.1
  have ht : 0 < (B.normalize hL).f x := mul_pos (inv_pos.mpr hL) (sub_pos.mpr hx)
  have hd' : DifferentiableAt ℝ (B.normalize hL).g x := hd.const_smul L⁻¹
  have H := strict_N hp hp' hm.1 hm.2 (B.normalized_pl hL) (B.normalized_nn hL) ht hd' hN
  rw [B.step_eq] at H
  change L⁻¹*(f ((gd γ g)^[N] x)-f₀) < rate (μ/L) (γ*L)^N*(L⁻¹*(f x-f₀)) at H
  rw [mul_left_comm _ L⁻¹] at H
  exact lt_of_mul_lt_mul_left H (inv_pos.mpr hL).le

theorem forced_irregular (h : Valid L μ γ) (hm : Middle L μ γ) (B : Objective f g L μ f₀)
    (hx : f₀ < f x)
    (he : ∀ N : ℕ, f ((gd γ g)^[N] x)-f₀ = rate (μ/L) (γ*L)^N*(f x-f₀)) (j : ℕ) :
    ¬ DifferentiableAt ℝ g ((gd γ g)^[j] x) := by
  intro hd
  have hp := div_pos h.1 h.pos
  have hp' := (div_lt_one h.pos).mpr h.2.1
  have hr : 0 < rate (μ/L) (γ*L) := lt_of_le_of_lt (sq_nonneg _) (strict_gap hp hp' hm.1 hm.2)
  have hj : f₀ < f ((gd γ g)^[j] x) := by
    rw [← sub_pos,he]
    exact mul_pos (pow_pos hr j) (sub_pos.mpr hx)
  have hs := strict_global h hm B hj hd Nat.one_pos
  have he' := he (j+1)
  rw [Function.iterate_succ_apply',pow_succ',mul_assoc] at he'
  rw [he j,pow_one,Function.iterate_one] at hs
  exact hs.ne he'

#print axioms strict_global
#print axioms forced_irregular
end PL01
