import Papers.UnitLimit
/-! Explicit Wallis estimates, no gamma-function asymptotics. -/
open MeasureTheory Module Set Filter Real TopologicalSpace
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Relative.OneQuery.Haar.Many
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  {μ : Measure A} {n d k : ℕ} {p ℓ e r h : ℝ}

open Submodule Sphere
variable {u v x y b w g : E} {F : Smooth E} {τ z c q : ℝ}

variable {K H J : Submodule ℝ E} {T S : Rot E}

open scoped Classical
variable {a s l : E} {t : ℝ}

variable {one : Bool} {Z : Memory E}

variable {i j : ℕ} {b₀ b₁ : ℝ}


lemma area_next (k : ℕ) : area (k+2)=((k:ℝ)+1)/(k+2)*area k := by
  unfold area
  rw [integral_sin_pow]
  simp

lemma area_product (k : ℕ) : ((k:ℝ)+1)*area k*area (k+1)=2*π := by
  induction k with
  | zero =>
    have h : area 1=2 := by simp [area,integral_sin];norm_num
    rw [h]
    simp [area]
    ring
  | succ k ih =>
    rw [area_next,Nat.cast_succ,show (k:ℝ)+1+1=k+2 by ring]
    calc
      _ = ((k:ℝ)+1)*area k*area (k+1) := by field_simp
      _ = _ := ih

lemma area_bounds (k : ℕ) :
    1 ≤ area (k+1)*√((k:ℝ)+3) ∧ area (k+1)*√((k:ℝ)+3) ≤ 8 := by
  have h0 : area (k+1) ≤ area k := integral_sin_pow_succ_le k
  have h1 : area (k+2) ≤ area (k+1) := integral_sin_pow_succ_le (k+1)
  have h2 := area_product k
  have h3 := area_product (k+1)
  rw [Nat.cast_succ] at h3
  have h4 := mul_le_mul_of_nonneg_left h1
    (mul_nonneg (show 0 ≤ (k:ℝ)+1+1 by positivity) (area_pos (k+1)).le)
  have h5 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h0 (show 0 ≤ (k:ℝ)+1 by positivity)) (area_pos (k+1)).le
  have hs := area_pos (k+1)
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity)]
    nlinarith only [h3,h4,Real.pi_gt_three,sq_nonneg (area (k+1))]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,sq_sqrt (by positivity)]
  nlinarith only [h2,h5,Real.pi_lt_four,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sq_nonneg (area (k+1)))]

end PL01.Family.Relative.OneQuery.Haar.Many
