import Papers.FixedSpread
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

omit [CompleteSpace E] in
lemma reweight (hn : 0<N) (Z : E) (G : ℕ → E) (i : ℕ) :
    ∑ j ∈ Finset.range (N+1),wt N j*⟪Z,G i-G j⟫=
      weight N*⟪Z,G i⟫-⟪Z,center N G⟫ := by
  simp only [center,front,inner_sum,real_inner_smul_right,inner_sub_right,
    mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,sum_weights hn]

namespace Scene
variable (m : Scene F N δ)
include m

lemma at_sum (hi : i ≤ N) :
    |⟪whole F N,gp F N i⟫-2*weight N| ≤ closeSum N*√δ := by
  have hh := absolute_sum (fun _ hj => m.pair hi hj) m.len
  rw [reweight m.len,show center N (gp F N)=whole F N from rfl,
    real_inner_self_eq_norm_sq] at hh
  have hl : baseline N-coarse N*δ ≤ ‖whole F N‖^2 := m.basic (narrow N)
  have hu := m.bank.2.1
  have hp := weight_bound m.len
  have hx := mul_le_mul_of_nonneg_left m.err (coarse_nn N)
  have hr := mul_le_mul_of_nonneg_right hp (mul_nonneg (coarse_nn N) m.root.1.le)
  unfold baseline at hl hu
  unfold closeSum
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ (by linarith only [hp] : 0<weight N) <;>
    linarith only [hu,hl,hx,hr,(abs_le.mp hh).1,(abs_le.mp hh).2,
      mul_nonneg (coarse_nn N) m.root.1.le]

end Scene


omit [CompleteSpace E] in
lemma isolate (hi : i<k) (N : ℕ) (G : ℕ → E) :
    ⟪G i,front N G k⟫-wt N i*‖G i‖^2 =
      ∑ j ∈ Finset.range k, wt N j*(if j=i then 0 else ⟪G i,G j⟫) := by
  have hh (j : ℕ) : wt N j*(if j=i then 0 else ⟪G i,G j⟫)=
      wt N j*⟪G i,G j⟫-(if j=i then wt N i*‖G i‖^2 else 0) := by
    by_cases h : j=i
    · simp [h]
    simp [h]
  simp only [front,inner_sum,real_inner_smul_right,hh,Finset.sum_sub_distrib]
  simp [Finset.mem_range,hi]

end Coin.Fixed
end PL01.Family
