import Papers.FixedTable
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

variable {N : ℕ} {G H M T S : ℕ → E}

def Tested (F : Smooth E) (s Z : E) (W B : ℝ) :=
  ∀ v : E, ∀ a : ℝ, (∀ y, a ≤ fee F s y+⟪negGrad F y,v⟫) → W*a ≤ B+⟪Z,v⟫

lemma weighted (h : Model (δ^2) F) (hd : 0<δ) (hτ : 0 < τ)
    (hu : δ*τ ≤ 1) (hw : 0 ≤ a) (ht : Tested F x Z a b) :
    2*a^2*(δ^2*credit F x)*(1-δ*τ)-2*a*δ*b/τ ≤ ‖Z‖^2 := by
  obtain ⟨v,hv,hf⟩ := h.slide (by positivity) x (r:=δ*τ) ⟨by positivity,hu⟩
  have hy := sq_nonneg ‖τ • Z-(a*δ) • v‖
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs] at hy
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<τ^2)
  rw [mul_sub, show τ^2*(2*a*δ*b/τ)=τ*(2*a*δ*b) by field_simp]
  linarith only [hy,mul_le_mul_of_nonneg_left hv (sq_nonneg a),
    mul_le_mul_of_nonneg_left (ht v _ hf) (show 0 ≤ 2*a*δ*τ by positivity)]

end Coin.Fixed
end PL01.Family
