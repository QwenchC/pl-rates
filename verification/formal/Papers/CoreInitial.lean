import Papers.CoreSlope
import Papers.CoreRow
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

lemma diagonal {f : Table → ℝ} (hf : Repr N f) :
    f (ref N)=∑ i ∈ Finset.range (N+1),f (spike i i)*(wt N i)⁻¹ := by
  rw [hf _ (ref_sym _),components_eq,lower]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_zero,add_zero,ref,ite_eq_left rfl]
  intro j hj
  rw [ref,ite_eq_right (mem_range.mp hj).ne',mul_zero]

lemma initial (hn : 0<N) (hk : k<N) (b : ℝ) :
    slope N k b 0 0=weight N/b*width N k := by
  have h := diagonal (repr_cost hk.le b 0 (damp (0:Shape N)) (serve (0:Shape N)))
  rw [show slope N k b 0 0=testCost N k b 0 (damp (0:Shape N)) (serve (0:Shape N)) (ref N)/2 by
    rw [h,slope,sum_div]
    apply sum_congr rfl
    intro i _
    rw [damp_zero]
    have := weight_pos N i
    field_simp
    ring]
  rw [damp_zero,serve_zero,testCost,sumW,sum_weights hn,gap_eq hk]
  ring

lemma bpos (hn : 2≤N) (k : ℕ) : 0<widthB N k :=
  sqrt_pos.mpr (mul_pos (by norm_num) (width_pos hn))

lemma bsq (hn : 2≤N) (k : ℕ) : widthB N k^2=2*width N k :=
  sq_sqrt (mul_nonneg (by norm_num) (width_pos hn).le)

lemma initial_price (hn : 2≤N) (hk : k<N) :
    price N k (widthB N k) 0 0=4*weight N^2*widthB N k := by
  have hn' : 0<N := by omega
  rw [price,initial hn' hk,damp_zero,sumW,sum_weights hn']
  have hb := bpos hn k
  field_simp
  linear_combination -2 * weight N ^ 2 * bsq hn k

end Core

end Coin.Fixed
end PL01.Family
