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

def Listed (F : Smooth E) (x D₀ : E) (n k : ℕ) (e : ℝ) :=
  ∀ j<k, Test F x D₀ n e (mark n (j+1))

lemma along (h : Supports F) (he : 0 ≤ e) (hL : Listed F x D₀ n k e) (hj : j ≤ k) :
    value F x D₀ (mark n j)+e ≤ 2^j*e := by
  induction j with
  | zero => simp [value,mark,rem]
  | succ j ih =>
    rw [pow_succ]
    linarith only [one_mark h he (hL j hj),ih (by omega)]

theorem pointwise (h : Supports F) (he : 0 ≤ e) (hL : Listed F x D₀ n k e) (hj : j ≤ k) :
    ‖negGrad F (x+D₀)-negGrad F x‖ ≤ ratio n^j*‖D₀‖+√(2*(2^j*e)) := by
  let y := x+mark n j • D₀
  have hn := (ratio_mid n).1
  have hg : ‖negGrad F (x+D₀)-negGrad F y‖ ≤ ratio n^j*‖D₀‖ := by
    apply le_trans (neg_lip _ _ _)
    rw [show x+D₀-y=ratio n^j • D₀ by unfold y mark;module,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hs : ‖negGrad F y-negGrad F x‖ ≤ √(2*(2^j*e)) := by
    have hh : value F x D₀ (mark n j)=rem F x y := rfl
    apply Real.le_sqrt_of_sq_le
    linarith only [rem_lower h x y,hh,he,along h he hL hj]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (negGrad F y) _).trans (add_le_add hg hs)

end Coin.Fixed
end PL01.Family
