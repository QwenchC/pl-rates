import Papers.CoreExpand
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

abbrev Shape (N : ℕ) := Fin (N+1) → Fin (N+1) → ℝ
def lift (x : Shape N) : Table :=
  fun i j => x (Fin.ofNat _ i) (Fin.ofNat _ j)
def damp (x : Shape N) (i : ℕ) := √(wt N i^2-lift x i i)
def serve (x : Shape N) : Table := fun i j =>
  paired (damp x) i j+lift x i j
def costMap (N k : ℕ) (b : ℝ) (q : ℝ × Shape N) : Shape N :=
  fun i j => testCost N k b q.1 (damp q.2) (serve q.2) (spike i j)

lemma weight_pos (N i : ℕ) : 0 < wt N i := by linarith only [(wt_bound N i).1]

@[simp] lemma lift_zero (N : ℕ) (i j : ℕ) : lift (0 : Shape N) i j=0 := rfl

@[simp] lemma damp_zero (N : ℕ) : damp (0 : Shape N)=wt N := by
  funext i
  rw [damp,lift_zero,sub_zero,sqrt_sq (weight_pos N i).le]

@[simp] lemma serve_zero (N : ℕ) : serve (0 : Shape N)=paired (wt N) := by
  funext i j
  rw [serve,damp_zero,lift_zero,add_zero]

lemma damp_cont (N i : ℕ) : ContDiffAt ℝ 1 (fun x : Shape N => damp x i) 0 := by
  unfold damp lift
  apply ContDiffAt.sqrt
  · fun_prop
  simpa using (sq_pos_of_pos (weight_pos N i)).ne'

lemma serve_cont (N i j : ℕ) : ContDiffAt ℝ 1 (fun x : Shape N => serve x i j) 0 := by
  have h := damp_cont N i
  have h' := damp_cont N j
  unfold serve paired lift
  fun_prop

end Core

end Coin.Fixed
end PL01.Family
