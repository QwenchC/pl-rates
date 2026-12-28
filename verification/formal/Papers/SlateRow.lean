import Papers.SlateConvolution
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J : ℕ → ℤ}

def row (d : ℕ) (F : ℕ → ℤ) (i j : ℕ) := F (i*(2*d)+j)
def matconv (d : ℕ) (F G : ℕ → ℤ) (l : ℕ) :=
  conv d F (row d G (l/(2*d))) (l%(2*d))
def Sparse (d n : ℕ) (F : ℕ → ℤ) : Prop :=
  ∀ i< n,∀ j<2*d,d≤j → row d F i j=0

lemma sparse_keep (d n : ℕ) (F : ℕ → ℤ) :
    Sparse d n (keep (below (2*d) d) F) := by
  intro i hi j hj h
  simp only [row,keep,below,row_mod i _ _ hj,ite_eq_right (not_lt.mpr h),ite_true]

lemma row0 (d : ℕ) (F : ℕ → ℤ) : row d F 0=F := by funext i;simp [row]
lemma row_mul (hj : j<2*d) (i : ℕ) (F G : ℕ → ℤ) :
    row d (matconv d F G) i j=conv d F (row d G i) j := by
  rw [row,matconv,row_div _ _ _ hj,row_mod _ _ _ hj]
lemma row_mul_eq (i d : ℕ) (F G : ℕ → ℤ) (w : ℕ) :
    evalZ w (2*d) (row d (matconv d F G) i)=evalZ w d F*evalZ w d (row d G i) := by
  have he := eval_congr (n:=2*d) (F:=row d (matconv d F G) i)
    (G:=conv d F (row d G i)) (fun _ hj => row_mul hj i F G) w
  rw [he]
  simpa only [Int.cast_id,evalZ] using! conv_eval d F (row d G i) (radix w:ℤ)

lemma taxi_rows (d n : ℕ) (F : ℕ → ℤ) :
    taxi (n*(2*d)) F=∑ i∈range n,taxi (2*d) (row d F i) := sum_rows _ _ _
lemma eval_rows (w d n : ℕ) (F : ℕ → ℤ) :
    evalZ w (n*(2*d)) F=∑ i∈range n,evalZ w (2*d) (row d F i)*(radix w:ℤ)^(i*(2*d)) := by
  rw [evalZ,sum_rows]
  apply sum_congr rfl
  intro i hi
  rw [evalZ,sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [row,pow_add]
  ring
lemma strip {M : Type*} [AddCommMonoid M] {P : ℕ → M} (hp : ∀ j<2*d,d≤j → P j=0) :
    ∑ j∈range (2*d),P j=∑ j∈range d,P j := by
  rw [← prefix_sum (show d≤2*d by omega) P]
  apply sum_congr rfl
  intro j hj
  split
  · rfl
  next h => exact hp j (mem_range.mp hj) (le_of_not_gt h)
lemma Sparse.eval (H : Sparse d n F) (hi : i< n) (w : ℕ) :
    evalZ w (2*d) (row d F i)=evalZ w d (row d F i) := by
  apply strip
  intro j hj h
  rw [H i hi j hj h,zero_mul]
lemma Sparse.norm (H : Sparse d n F) (hi : i< n) :
    taxi (2*d) (row d F i)=taxi d (row d F i) := by
  apply strip
  intro j hj h
  rw [H i hi j hj h]
  rfl

end PL01.Family.TwoQuery.Slate
