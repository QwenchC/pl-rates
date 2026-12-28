import Papers.CoreDistance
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

namespace Core
open Finset
variable {N m : ℕ} {G H T : ℕ → E} {M D' : Table} {w h : ℕ → ℝ} {σ s v : ℝ}

lemma inside (h : i+1<N) : wt N (i+1)=1 := by simp [wt_node,node,h.ne]

lemma after (hi : i<N) (hj : j ≤ i) : level N i j=((i-j:ℕ):ℝ) := by
  induction i with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hj]
    simp [level,residual]
  | succ i ih =>
    rcases Nat.lt_or_eq_of_le hj with h|rfl
    · rw [level,delta_res,near_dot h,diag_dot,inside hi,
        ←level,ih (by omega) (by omega),show i+1-j=i-j+1 by omega]
      push_cast
      ring
    simp [level,residual]

lemma before (i n : ℕ) (hj : i+n+1≤N) : level N i (i+n+1)=(n:ℝ) := by
  induction n generalizing i with
  | zero => simpa [level] using delta_same (paired (wt N)) (ref N) i
  | succ n ih =>
    have h := delta_res (paired (wt N)) (ref N) i (i+(n+1)+1)
    rw [later_dot _ _ (by omega),diag_dot,inside (by omega),←level,←level] at h
    have ht := ih (i+1) (by omega)
    rw [show i+1+n+1=i+(n+1)+1 by omega] at ht
    push_cast
    linarith only [ht,h,show (1:ℝ)⁻¹=1 by norm_num]

lemma level_eq (hi : i<N) (hj : j≤N) : level N i j=(off i j:ℝ) := by
  rcases le_or_gt j i with h|h
  · rw [after hi h,off,show j-(i+1)=0 by omega,Nat.add_zero]
  have he := before i (j-(i+1)) (N:=N) (by omega)
  rw [show i+(j-(i+1))+1=j by omega] at he
  rwa [off,show i-j=0 by omega,zero_add]

lemma gap_eq (hk : k<N) : gaps N k (wt N) (paired (wt N)) (ref N)=width N k := by
  apply sum_congr rfl
  intro j hj
  rw [←level,level_eq hk (Nat.le_of_lt_succ (mem_range.mp hj))]

lemma width_pos (hn : 2≤N) : 0<width N k := by
  apply sum_pos'
  · intro j _
    exact mul_nonneg (weight_pos N j).le (Nat.cast_nonneg _)
  by_cases h : k=0
  · exact ⟨2,mem_range.mpr (by omega),mul_pos (weight_pos _ _)
      (Nat.cast_pos.mpr (by unfold off;omega))⟩
  exact ⟨0,mem_range.mpr (by omega),mul_pos (weight_pos _ _)
    (Nat.cast_pos.mpr (by unfold off;omega))⟩

end Core

end Coin.Fixed
end PL01.Family
