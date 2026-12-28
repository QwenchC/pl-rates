import Papers.SlatePiece
import Mathlib.Analysis.Complex.Basic
open Finset Complex
noncomputable section
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y : ℕ} {F G J K L : ℕ → ℤ}
variable {A : Grid} {z f g α β γ : ℂ} {U : ℕ → ℂ}

def horner (k : ℕ) (F : ℕ → ℤ) (z : ℂ) := ∑ i∈range k,(F i:ℂ)*z^i
def rows (d n : ℕ) (G : ℕ → ℤ) (z : ℂ) (U : ℕ → ℂ) :=
  ∑ i∈range n,U i*horner (2*d) (row d G i) z
def model (A : Grid) (F G : ℕ → ℤ) (z : ℂ) (U : ℕ → ℂ) :=
  horner (2*A.d) F z+rows A.d A.n G z U
def Domain (A : Grid) (z : ℂ) (U : ℕ → ℂ) : Prop :=
  ‖z‖≤1 ∧ ∀ i<A.n,‖U i‖≤1

lemma horner_norm (hz : ‖z‖≤1) (k : ℕ) (F : ℕ → ℤ) :
    ‖horner k F z‖≤(taxi k F:ℝ) := by
  rw [taxi,Nat.cast_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul,norm_pow,Complex.norm_intCast]
  have he : ((F i).natAbs:ℝ)=|(F i:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  rw [he]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
lemma rows_norm (hz : ‖z‖≤1) (hu : ∀ i< n,‖U i‖≤1) (d : ℕ) (G : ℕ → ℤ) :
    ‖rows d n G z U‖≤(taxi (n*(2*d)) G:ℝ) := by
  rw [taxi_rows,Nat.cast_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hu i (mem_range.mp hi))).trans
    (horner_norm hz _ _)
lemma horner_congr (he : ∀ i< n,F i=G i) (z : ℂ) : horner n F z=horner n G z :=
  sum_congr rfl fun _ hi => by rw [he _ (mem_range.mp hi)]
lemma Sparse.horner_trim (H : Sparse d n F) (hi : i< n) (z : ℂ) :
    horner (2*d) (row d F i) z=horner d (row d F i) z := by
  apply strip
  intro j hj he
  rw [H i hi j hj he,Int.cast_zero,zero_mul]
lemma Sparse.trim0 (H : Sparse d 1 F) (z : ℂ) : horner (2*d) F z=horner d F z := by
  simpa only [row0] using H.horner_trim (by decide : 0<1) z
lemma horner_mul (H : Sparse d 1 F) (K : Sparse d 1 G) (z : ℂ) :
    horner (2*d) (matconv d F G) z=horner (2*d) F z*horner (2*d) G z := by
  have he : ∀ i<2*d,matconv d F G i=conv d F G i := by
    intro i hi
    rw [matconv,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi,row0]
  rw [horner_congr he,H.trim0,K.trim0]
  exact conv_eval _ _ _ _
lemma rows_mul (H : Sparse d 1 F) (K : Sparse d n G) (z : ℂ) (U : ℕ → ℂ) :
    rows d n (matconv d F G) z U=horner (2*d) F z*rows d n G z U := by
  rw [rows,rows,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [horner_congr (G:=conv d F (row d G i)) (fun _ hj => row_mul hj i F G),
    H.trim0,K.horner_trim (mem_range.mp hi)]
  unfold horner
  rw [conv_eval]
  ring

end PL01.Family.TwoQuery.Slate
