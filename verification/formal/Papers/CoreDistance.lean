import Papers.CoreForm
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

def ref (N : ℕ) : Table := fun i j => if i=j then (wt N i)⁻¹ else 0
def off (i j : ℕ) : ℕ := i-j+(j-(i+1))
def width (N i : ℕ) := ∑ j ∈ Finset.range (N+1),wt N j*(off i j:ℝ)
def widthB (N i : ℕ) := √(2*width N i)
def level (N i j : ℕ) := residual (paired (wt N)) (ref N) i j

lemma delta_res (D' M : Table) (i j : ℕ) :
    residual D' M (i+1) j = residual D' M i j+dot D' M (i+1) j-dot D' M (i+1) (i+1) := by
  simp only [residual,debit,mark,sum_range_succ];ring

lemma delta_same (D' M : Table) (i : ℕ) :
    residual D' M i (i+1)=0 := by
  have h := delta_res D' M i (i+1)
  rw [show residual D' M (i+1) (i+1)=0 by simp [residual]] at h
  linarith

lemma diag_dot (D' : Table) (N i : ℕ) : dot D' (ref N) i i=(wt N i)⁻¹ := by
  unfold dot
  rw [sum_eq_zero,add_zero]
  · exact ite_eq_left rfl
  intro j hj
  rw [ref,ite_eq_right (mem_range.mp hj).ne',mul_zero]

lemma near_dot (hj : j < i) :
    dot (paired (wt N)) (ref N) i j=2*wt N i := by
  rw [dot,ref,ite_eq_right hj.ne,zero_add,sum_eq_single_of_mem j (mem_range.mpr hj)]
  · rw [paired,ref,ite_eq_left rfl,mul_assoc,mul_inv_cancel₀ (weight_pos N j).ne',mul_one]
  intro l _ hl
  rw [ref,ite_eq_right hl.symm,mul_zero]

lemma later_dot (D' : Table) (N : ℕ) (hj : i<j) : dot D' (ref N) i j=0 := by
  rw [dot,ref,ite_eq_right hj.ne',zero_add]
  apply sum_eq_zero
  intro l hl
  rw [ref,ite_eq_right ((mem_range.mp hl).trans hj).ne',mul_zero]

end Core

end Coin.Fixed
end PL01.Family
