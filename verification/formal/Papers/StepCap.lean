import Papers.StepBlend
open Real Set Filter Module Submodule
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Steps
open Oracle Oracle.Ill.Batch Interp
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {δ τ η β κ L A b J K Q r t c s z a h w p : ℝ} {n N k i j l m o : ℕ}
variable {P W V : Submodule ℝ E} {U X Y Z e v x y q g u B : E} {M : Alg E}
variable {G T : ℕ → E} {f : Smooth E} {H : Set (E × ℝ)}

variable {R : Constants N}

open Finset

lemma anchor_bill (hj : j≤N) (i : ℕ) (A : ℝ) :
    (∑ l ∈ range (N+1),cash N i l*anchor A N j l)=A*(off i j:ℝ) := by
  have hw : 0<wt N j := by linarith only [(wt_bound N j).1]
  rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · simp only [anchor,cash,ite_true]
    field_simp
  intro l _ hl
  rw [anchor,ite_eq_right hl,mul_zero]

omit [FiniteDimensional ℝ E]
namespace Approx
variable (H₀ : Approx R P G v A τ N)
include H₀

lemma row (hi : i<N) (hj : j≤N) (ht : 0≤τ) :
    ⟪G j,blend G N i⟫ ≤ A*(off i j:ℝ)+(N+1:ℝ)*N*(3*R.L)*τ := by
  have h₁ : 0≤3*R.L*τ := by have := R.Lp;positivity
  rw [blend,inner_sum,← anchor_bill hj i A,← sub_le_iff_le_add',← sum_sub_distrib]
  calc
    _ ≤ ∑ _l ∈ range (N+1),(N:ℝ)*(3*R.L*τ) := by
      apply sum_le_sum
      intro l hl
      have he := Nat.le_of_lt_succ (mem_range.mp hl)
      rw [real_inner_smul_right,← mul_sub]
      exact (mul_le_mul_of_nonneg_left (abs_le.mp (H₀.gram j hj _ he)).2
        (cash_range hi he).1).trans (mul_le_mul_of_nonneg_right (cash_range hi he).2 h₁)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ];ring

lemma ceiling (hi : i<N) (hj : j≤N) (ht : 0≤τ) :
    ⟪G j,adjust R G v τ i⟫ ≤ A*(off i j:ℝ)-toll R.L N*τ := by
  rw [adjust,inner_sub_right,real_inner_smul_right,H₀.pair _ hj,R.cost]
  linarith only [H₀.row hi hj ht]

end Approx

end PL01.Family.Coin.Fixed.Core.Steps
