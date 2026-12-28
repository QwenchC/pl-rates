import Papers.FixedMean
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

def loose (N : ℕ) := ((N:ℝ)+1)*off N
def diag (N : ℕ) := closeSum N+loose N
lemma loose_nn (N : ℕ) : 0 ≤ loose N := mul_nonneg (by positivity) (off_nn N)
lemma diag_nn (N : ℕ) : 0 ≤ diag N :=
  add_nonneg (add_nonneg (swing_nn N) (coarse_nn N)) (loose_nn N)

lemma sum_est {f : ℕ → ℝ} (hk : k ≤ N+1) (hr : 0 ≤ r) (h : ∀ j < k, |f j| ≤ r) :
    |∑ j ∈ Finset.range k,f j| ≤ ((N:ℝ)+1)*r := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun j hj => h j (Finset.mem_range.mp hj))).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hr

lemma mag (N j : ℕ) : |wt N j| ≤ 1 := by
  rw [abs_of_nonneg (by linarith only [(wt_bound N j).1] : 0 ≤ wt N j)]
  exact (wt_bound N j).2

namespace Scene
variable (m : Scene F N δ)
include m

lemma other (hi : i<k) (hk : k ≤ N+1) :
    |⟪gp F N i,partialSum F N k⟫-wt N i*‖gp F N i‖^2| ≤ loose N*√δ := by
  rw [partialSum,isolate hi,loose,mul_assoc]
  apply sum_est hk (mul_nonneg (off_nn N) m.root.1.le)
  intro j hj
  rw [abs_mul]
  apply le_trans (mul_le_of_le_one_left (abs_nonneg _) (mag _ _))
  split
  · rw [abs_zero]
    exact mul_nonneg (off_nn N) m.root.1.le
  exact m.ortho (by omega) (by omega) (by omega)

lemma diagonal (hi : i ≤ N) :
    |wt N i*‖gp F N i‖^2-2*weight N| ≤ diag N*√δ := by
  have hx := m.other (Nat.lt_succ_of_le hi) le_rfl
  have ht := m.at_sum hi
  change |⟪gp F N i,whole F N⟫-_| ≤ _ at hx
  rw [real_inner_comm] at hx
  rw [diag,abs_le]
  constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hx).1,
    (abs_le.mp hx).2]

lemma later (hi : k ≤ i) (ht : i ≤ N) :
    |⟪gp F N i,partialSum F N k⟫| ≤ loose N*√δ := by
  rw [partialSum,front,inner_sum,loose,mul_assoc]
  apply sum_est (by omega) (mul_nonneg (off_nn N) m.root.1.le)
  intro j hj
  rw [real_inner_smul_right,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mag _ _)).trans
    (m.ortho ht (by omega) (by omega))

end Scene

end Coin.Fixed
end PL01.Family
