import Papers.FixedSpreadFee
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

variable {s : ℕ}
variable {d : ℝ}

def edge (N : ℕ) := previous N (N-1)+coarse N
def error (N : ℕ) := edge N+rangeError N+(reach N+2*high N)*depth N

lemma edge_nn (N : ℕ) : 0 ≤ edge N :=
  add_nonneg ((range_nn N).trans (previous_nn _ _)) (coarse_nn _)
lemma error_nn (N : ℕ) : 0 ≤ error N :=
  add_nonneg (add_nonneg (edge_nn N) (range_nn N)) (mul_nonneg
    (add_nonneg (reach_nn N) (mul_nonneg (by norm_num) (high_nn N)))
    (zero_le_one.trans (depth_gt _)))

namespace Scene
variable (m : Scene F N δ)
include m

lemma edge_bound (hj : j ≤ N) :
    fee F (loc F N (N-1)) (loc F N j) ≤
      ⟪gp F N j,bundle N 0 (N-1) (gp F N)⟫+edge N*√δ := by
  have hh := m.len
  unfold edge
  by_cases he : j=N
  · subst j
    have hs := m.adjacent (by omega : N-1<N)
    rw [Nat.sub_add_cancel hh] at hs
    linarith only [hs,(abs_le.mp (m.crossing (by omega : N-1 ≤ N) le_rfl 0)).1,
      mul_le_mul_of_nonneg_left m.err (coarse_nn N),
      mul_le_mul_of_nonneg_right (previous_nn N (N-1)) m.root.1.le]
  linarith only [m.forward (by omega : j ≤ N-1) (by omega),
    mul_nonneg (coarse_nn N) m.root.1.le]

lemma collapse_aux (hj : j ≤ N) (hn : close F N 0 (N-1) ≤ d) :
    fee F (visit F N 0 (N-1)) (loc F N j) ≤
      (edge N+rangeError N)*√δ+(reach N+2*high N)*d := by
  let V := bundle N 0 (N-1) (gp F N)
  let x := loc F N (N-1)
  let Y := negGrad F (x-V)-gp F N (N-1)
  have hY : ‖Y‖ ≤ d := hn
  have hd := (norm_nonneg _).trans hY
  have hle := Nat.sub_le N 1
  have hn' := m.bundle_bound hle 0
  have hp : fee F (x-V) x ≤ d*reach N :=
    (excess m.supports x V).trans (mul_le_mul hY hn' (norm_nonneg _) hd)
  have he : tip F (x-V)-tip F x=Y-V := by
    rw [tip,tip,show negGrad F x=gp F N (N-1) by rfl]
    unfold Y;abel
  have hx := next_support F x (x-V) (loc F N j)
  rw [he,inner_sub_right,show negGrad F x=gp F N (N-1) from rfl,
    show negGrad F (loc F N j)=gp F N j from rfl] at hx
  rw [inner_sub_left _ _ V] at hx
  have hu := pair_cost (m.g_bound hle) (m.g_bound hj) hY
  unfold x V at hx hp
  rw [visit]
  linarith only [hx,hp,(abs_le.mp hu).1,m.edge_bound hj,(abs_le.mp (m.crossing le_rfl hle 0)).2]

theorem collapse (h : Grid δ r k) (run : Done F N k (schedule N)) (hj : j ≤ N) :
    fee F (visit F N 0 (N-1)) (loc F N j) ≤ error N*r^(chi N) := by
  have hs := mul_le_mul_of_nonneg_left (residual m.hn h).1 (add_nonneg (edge_nn N) (range_nn N))
  unfold error
  linarith only [m.collapse_aux hj (m.final_close h run),hs]

end Scene

end Coin.Fixed
end PL01.Family
