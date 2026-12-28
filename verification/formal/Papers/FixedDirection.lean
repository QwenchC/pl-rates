import Papers.FixedTarget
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

variable {o : ℕ}

def reach (N : ℕ) := (N:ℝ)*spanSize N
def rangeError (N : ℕ) := (N:ℝ)*loose N
lemma span_nn (N : ℕ) : 0 ≤ spanSize N := by linarith only [high_lo N,high_span N]
lemma reach_nn (N : ℕ) : 0 ≤ reach N := mul_nonneg (by positivity) (span_nn _)
lemma range_nn (N : ℕ) : 0 ≤ rangeError N := mul_nonneg (by positivity) (loose_nn _)

namespace Scene
variable (m : Scene F N δ)
include m

lemma bundle_bound (hi : i ≤ N) (o : ℕ) : ‖bundle N o i (gp F N)‖ ≤ reach N := by
  have hb (j : ℕ) (hj : j ∈ Finset.range i) : ‖cut N o i j • gp F N j‖ ≤ (N:ℝ)*high N := by
    have hh := Finset.mem_range.mp hj
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (cut_abs hi hh o) (m.g_bound (hh.le.trans hi)) (norm_nonneg _) (by positivity)
  have ht : (i:ℝ) ≤ N := by exact_mod_cast hi
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,reach,spanSize,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [ht])
    (by linarith only [high_lo N])) (by positivity)

lemma partial_bound (hi : i ≤ N+1) : ‖partialSum F N i‖ ≤ spanSize N := by
  have hb (j : ℕ) (hj : j ∈ Finset.range i) : ‖wt N j • gp F N j‖ ≤ high N := by
    have hh := Finset.mem_range.mp hj
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (mag N j)).trans (m.g_bound (by omega))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hb).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,spanSize]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by linarith only [high_lo N])

lemma crossing (hi : i ≤ j) (hj : j ≤ N) (o : ℕ) :
    |⟪gp F N j,bundle N o i (gp F N)⟫| ≤ rangeError N*√δ := by
  rw [bundle,inner_sum,rangeError,loose]
  have he : (N:ℝ)*(((N:ℝ)+1)*off N)*√δ=((N:ℝ)+1)*((N:ℝ)*(off N*√δ)) := by ring
  rw [he]
  have ht := off_nn N
  apply sum_est (by omega) (by positivity)
  intro k hk
  rw [real_inner_smul_right,abs_mul]
  exact mul_le_mul (cut_abs (hi.trans hj) hk o)
    (m.ortho hj (by omega) (by omega)) (abs_nonneg _) (by positivity)

end Scene

end Coin.Fixed
end PL01.Family
