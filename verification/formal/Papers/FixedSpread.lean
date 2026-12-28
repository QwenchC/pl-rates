import Papers.FixedOrth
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

def swing (N : ℕ) := coarse N+4*high N^2
def closeSum (N : ℕ) := swing N+coarse N
lemma swing_nn (N : ℕ) : 0 ≤ swing N := add_nonneg (coarse_nn N) (by positivity)

lemma absolute_sum {f : ℕ → ℝ} (h : ∀ i ≤ N, |f i| ≤ r) (hn : 0<N) :
    |∑ i ∈ Finset.range (N+1),wt N i*f i| ≤ weight N*r := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [←sum_weights hn,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have ht : 0 ≤ wt N i := by linarith only [(wt_bound N i).1]
  rw [abs_mul,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) ht

namespace Scene
variable (m : Scene F N δ)
include m

lemma g_bound (hi : i ≤ N) : ‖gp F N i‖ ≤ high N := (m.size (narrow N) hi).2

lemma spread (hi : i ≤ N) (hj : j ≤ N) :
    ⟪whole F N,gp F N i-gp F N j⟫ ≤ swing N*√δ := by
  have ht := m.shifted hi (m.size (narrow N) hj).1 ⟨m.root.1.le,m.root.2⟩
  have he : negGrad F (site F (ideal N) j)=gp F N j := rfl
  rw [he,norm_add_sq_real,norm_smul,Real.norm_eq_abs,abs_of_pos m.root.1,
    real_inner_smul_right,mul_pow,sq_sqrt m.hp.le,inner_sub_right] at ht
  have hu : ‖gp F N j-gp F N i‖ ≤ 2*high N := by
    linarith only [norm_sub_le (gp F N j) (gp F N i),m.g_bound hj,m.g_bound hi]
  have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) m.hp.le
  rw [inner_sub_right]
  apply le_of_mul_le_mul_left _ m.root.1
  rw [←mul_assoc, mul_comm (√δ) (swing N),mul_assoc,←sq,sq_sqrt m.hp.le]
  unfold swing
  linarith only [ht,hx,m.bank.2.1,mul_nonneg (coarse_nn N) m.hp.le,
    mul_nonneg (sq_nonneg (high N)) m.hp.le]

lemma pair (hi : i ≤ N) (hj : j ≤ N) :
    |⟪whole F N,gp F N i-gp F N j⟫| ≤ swing N*√δ := by
  have hv := m.spread hj hi
  rw [←neg_sub,inner_neg_right] at hv
  exact abs_le.mpr ⟨by linarith only [hv],m.spread hi hj⟩

end Scene

end Coin.Fixed
end PL01.Family
