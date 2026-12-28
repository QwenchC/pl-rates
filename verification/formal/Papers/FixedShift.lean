import Papers.FixedMove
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

lemma rem_nonneg (h : Supports F) (x y : E) : 0 ≤ rem F x y :=
  (div_nonneg (sq_nonneg _) (by norm_num)).trans (rem_lower h x y)

lemma rem_upper (F : Smooth E) (x y : E) : rem F x y ≤ ‖y-x‖^2/2 := by
  have hh := (abs_le.mp (F.quadratic x (y-x))).2
  rw [add_sub_cancel] at hh
  rw [rem,negGrad,inner_neg_left]
  linarith only [hh]

lemma rem_segment (h : Supports F) (hβ : β ∈ Icc (0:ℝ) 1) (x V : E) :
    rem F x (x-β • V) ≤ β*rem F x (x-V) := by
  have hy := mul_nonneg hβ.1 (rem_nonneg h (x-β • V) (x-V))
  have hx := mul_nonneg (sub_nonneg.mpr hβ.2) (rem_nonneg h (x-β • V) x)
  simp only [rem,inner_sub_right,real_inner_smul_right] at hx hy ⊢
  linarith only [hx,hy]

lemma segment_shift (h : Supports F) (hβ : β ∈ Icc (0:ℝ) 1)
    (hm : β*rem F x (x-V) ≤ e)
    (hy : y=x-β • V+X) (hP : negGrad F y-negGrad F x=P) :
    ‖P‖ ≤ ‖X‖+√(2*e) := by
  have ht := (rem_lower h _ _).trans ((rem_segment h hβ x V).trans hm)
  have he : ‖negGrad F (x-β • V)-negGrad F x‖ ≤ √(2*e) :=
    Real.le_sqrt_of_sq_le (by linarith only [ht])
  have hj := neg_lip F y (x-β • V)
  rw [show y-(x-β • V)=X by rw [hy,add_sub_cancel_left]] at hj
  rw [←hP]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (negGrad F (x-β • V)) _).trans (add_le_add hj he)

end Coin.Fixed
end PL01.Family
