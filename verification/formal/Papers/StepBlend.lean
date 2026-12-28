import Papers.StepFinal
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
def cash (N i j : ℕ) := wt N j*(off i j:ℝ)
def blend (G : ℕ → E) (N i : ℕ) := ∑ j ∈ range (N+1),cash N i j • G j
def adjust (R : Constants N) (G : ℕ → E) (v : E) (τ : ℝ) (i : ℕ) :=
  blend G N i-(R.J*τ) • v

lemma cash_range (hi : i<N) (hj : j≤N) : cash N i j ∈ Icc (0:ℝ) N := by
  unfold cash
  constructor
  · exact mul_nonneg (le_trans (by norm_num) (wt_bound _ _).1) (by positivity)
  exact (mul_le_of_le_one_left (by positivity) (wt_le _ _)).trans (off_le hi hj)


omit [FiniteDimensional ℝ E]
namespace Approx
variable (H₀ : Approx R P G v A τ N)
include H₀

lemma inside (i : ℕ) : adjust R G v τ i ∈ P := by
  apply P.sub_mem _ (P.smul_mem _ H₀.z)
  exact P.sum_mem fun j hj => P.smul_mem _ (H₀.mem _ (Nat.le_of_lt_succ (mem_range.mp hj)))

lemma worth (i : ℕ) : ⟪v,blend G N i⟫=width N i := by
  rw [blend,inner_sum,width]
  apply sum_congr rfl
  intro j hj
  rw [real_inner_smul_right,real_inner_comm,H₀.pair _ (Nat.le_of_lt_succ (mem_range.mp hj)),
    mul_one];rfl

lemma size (hi : i<N) : ‖blend G N i‖≤(N+1:ℝ)*N*R.L := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range (N+1),(N:ℝ)*R.L := by
      apply sum_le_sum
      intro j hj
      have h := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [norm_smul,Real.norm_of_nonneg (cash_range hi h).1]
      exact mul_le_mul (cash_range hi h).2 (H₀.norm _ h) (norm_nonneg _) (by positivity)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ];ring

end Approx

end PL01.Family.Coin.Fixed.Core.Steps
