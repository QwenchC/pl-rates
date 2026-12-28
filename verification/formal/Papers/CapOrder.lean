import Papers.CapCompare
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


def scaleD (d : ℕ) := (d:ℝ)*√(d:ℝ)
def scaleK (k : ℕ) := area (k+1)*(((k:ℝ)+2)*(k+4))
def rateD (e : ℝ) (d : ℕ) := e^d/scaleD d

lemma scale_bounds (k : ℕ) : scaleD (k+3) ≤ 2*scaleK k ∧ scaleK k ≤ 8*scaleD (k+3) := by
  unfold scaleD scaleK
  push_cast
  have hp := area_pos (k+1)
  have hs : 0<√((k:ℝ)+3) := by positivity
  have he := sq_sqrt (show 0≤(k:ℝ)+3 by positivity)
  obtain ⟨h1,h2⟩ := area_bounds k
  have h3 : ((k:ℝ)+3)^2≤2*((k+2)*(k+4)) := by nlinarith [(Nat.cast_nonneg (α:=ℝ) k)]
  have h4 : ((k:ℝ)+2)*(k+4)≤(k+3)^2 := by nlinarith
  constructor
  · apply le_of_mul_le_mul_right _ hs
    have hv := mul_le_mul_of_nonneg_right h1 (show 0≤((k:ℝ)+2)*(k+4) by positivity)
    linarith only [h3,hv,congrArg (fun t : ℝ => ((k:ℝ)+3)*t) he]
  apply le_of_mul_le_mul_right _ hs
  have hv := mul_le_mul_of_nonneg_right h2 (show 0≤((k:ℝ)+2)*(k+4) by positivity)
  linarith only [h4,hv,congrArg (fun t : ℝ => ((k:ℝ)+3)*t) he]

lemma scale_pos (hd : 0<d) : 0<scaleD d := by unfold scaleD; positivity

lemma first_order (he : 0<e) (he' : e<1) (hd : 3≤d) :
    e/2*rateD e d ≤ e^2-L d e ∧ e^2-L d e ≤ 8*e/√(1-e^2)*rateD e d := by
  obtain ⟨k,rfl⟩ : ∃ k, d=k+3 := ⟨d-3,by omega⟩
  have hs := scale_pos (show 0<k+3 by omega)
  have he2 : 0 < √(1-e^2) := sqrt_pos.mpr (by nlinarith)
  have h0 := sub_nonneg.mpr (L_cap (k+1) e)
  obtain ⟨h₁,h₂⟩ := scale_bounds k
  obtain ⟨h₃,h₄⟩ := scaled k he.le he'.le
  change 4*e^(k+4)≤_ at h₃
  rw [mul_assoc (e^2-L (k+3) e),pow_succ e (k+3)] at h₃ h₄
  change 4*(e^(k+3)*e) ≤ (e^2-L (k+3) e)*scaleK k at h₃
  change √(1-e^2)*((e^2-L (k+3) e)*scaleK k) ≤ 4*(e^(k+3)*e) at h₄
  unfold rateD
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ hs]
    linarith only [h₃,mul_le_mul_of_nonneg_left h₂ h0]
  rw [← mul_div_assoc,le_div_iff₀ hs,div_mul_eq_mul_div,le_div_iff₀ he2]
  linarith only [h₄,mul_le_mul_of_nonneg_left h₁ (mul_nonneg he2.le h0)]

lemma rate_step (he : 0<e) (hd : 0<d) :
    rateD e d ≤ (9/e^2)*rateD e (d+2) := by
  have h₁ : 1≤(d:ℝ) := by exact_mod_cast hd
  have h₂ : (d:ℝ)+2 ≤ 3*d := by linarith
  have h₃ : √((d:ℝ)+2) ≤ 3*√(d:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    linarith
  have h : scaleD (d+2)≤9*scaleD d := by
    unfold scaleD;push_cast
    linarith only [mul_le_mul h₂ h₃ (by positivity) (by positivity)]
  have hp := scale_pos hd
  have hq := scale_pos (Nat.add_pos_left hd 2)
  unfold rateD
  rw [pow_add,← mul_div_assoc,div_mul_eq_mul_div,← mul_assoc,mul_div_cancel_right₀ _ (by positivity)]
  rw [div_le_div_iff₀ hp hq]
  linarith only [mul_le_mul_of_nonneg_left h (pow_nonneg he.le d)]

end PL01.Family.Relative.OneQuery.Haar.Many
