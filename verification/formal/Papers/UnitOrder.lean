import Papers.CapOrder
/-! Explicit order constants for the gap at every fixed positive horizon. -/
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


def upperConst (e : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => 8*e/√(1-e^2)+upperConst e n*(9/e^2)

lemma upper_nn (he : 0<e) (n : ℕ) : 0≤upperConst e n := by
  induction n with
  | zero => exact le_rfl
  | succ n h => rw [upperConst]; positivity

lemma credit_gap (he : 0<e) (he' : e<1) (n : ℕ) (hd : 2*n+3 ≤ d) :
    e^(2*n)-credit false e n d ≤ upperConst e n*rateD e d := by
  induction n generalizing d with
  | zero => simp [credit,upperConst]
  | succ n ih =>
    obtain ⟨k,rfl⟩ : ∃ k,d=k+2 := ⟨d-2,by omega⟩
    have hk : 0<k := by omega
    have hr : 0≤rateD e k := div_nonneg (pow_nonneg he.le _) (scale_pos hk).le
    have ha := mul_le_mul (ih (d:=k) (by omega)) (L_upper k he.le he'.le)
      (L_nonneg _ _) (mul_nonneg (upper_nn he n) hr)
    have hb := mul_le_mul_of_nonneg_left (rate_step he hk) (upper_nn he n)
    have hc := (first_order he he' (show 3≤k+2 by omega)).2
    have hu := mul_le_of_le_one_right (sub_nonneg.mpr (L_cap k e))
      (pow_le_one₀ he.le he'.le (n:=2*n))
    rw [credit,show nextRank false (k+2)=k by simp [nextRank,show ¬k=0 by omega],
      upperConst,Nat.mul_succ,pow_add]
    linarith only [ha,hb,hc,hu]

theorem unit_order (H : Valid 1 ℓ) (he : 0<e) (he' : e<1) (hn : 0<n) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ d : ℕ, 2*n+3≤d →
      c*(e^d/((d:ℝ)*√(d:ℝ))) ≤ e^(2*n)-WN d n 1 ℓ e ∧
      e^(2*n)-WN d n 1 ℓ e ≤ C*(e^d/((d:ℝ)*√(d:ℝ))) := by
  have hp := upper_nn he n
  refine ⟨e/2*e^(2*n-2),upperConst e n+1,by positivity,by positivity,fun d hd => ?_⟩
  have hx : cut e=e := min_eq_left he'.le
  have h₁ := (upper_many (show 0<d by omega) hn (by omega) ℓ he.le).trans (min_le_left _ _)
  have h₂ := lower_WN (one:=false) H he.le (by simp) (show 0<d by omega)
    (n:=n) (by change 2*n≤d;omega)
  rw [hx] at h₁ h₂
  have hs : e^(2*n)=e^2*e^(2*n-2) := by rw [← pow_add,show 2+(2*n-2)=2*n by omega]
  have h₃ := mul_le_mul_of_nonneg_right (first_order he he' (show 3≤d by omega)).1
    (pow_nonneg he.le (2*n-2))
  change _*rateD e d ≤ _ ∧ _ ≤ _*rateD e d
  constructor
  · linarith only [h₁,h₃,hs]
  have hr : 0≤rateD e d := div_nonneg (pow_nonneg he.le _) (scale_pos (by omega)).le
  linarith only [credit_gap he he' n hd,h₂,hr]

end PL01.Family.Relative.OneQuery.Haar.Many
