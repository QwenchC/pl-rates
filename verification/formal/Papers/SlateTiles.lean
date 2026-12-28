import Papers.SlateRow
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J : ℕ → ℤ}

lemma matconv_value (H : Sparse d 1 F) (K : Sparse d n G) (w : ℕ) :
    evalZ w (n*(2*d)) (matconv d F G)=evalZ w (2*d) F*evalZ w (n*(2*d)) G := by
  have h := H.eval (by decide : 0<1) w
  rw [row0] at h
  rw [h,eval_rows w d n,eval_rows w d n,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [row_mul_eq,K.eval (mem_range.mp hi),mul_assoc]

lemma matconv_norm (H : Sparse d 1 F) (K : Sparse d n G) :
    taxi (n*(2*d)) (matconv d F G)≤ taxi (2*d) F*taxi (n*(2*d)) G := by
  have h := H.norm (by decide : 0<1)
  rw [row0] at h
  rw [h,taxi_rows,taxi_rows,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [taxi_congr (G:=conv d F (row d G i)) (fun _ hj => row_mul hj i F G),
    K.norm (mem_range.mp hi)]
  exact conv_bound .. 

lemma mult_eq (D : Signed w h (2*d) x F) (E : Signed w h (n*(2*d)) y G)
    (H : Sparse d 1 F) (K : Sparse d n G) :
    let c := center w h (2*d)
    let e := center w h (n*(2*d))
    ((x*y+c*e:ℕ):ℤ)-((x*e+c*y:ℕ):ℤ)=evalZ w (n*(2*d)) (matconv d F G) := by
  dsimp only
  rw [matconv_value H K,← D.centered,← E.centered]
  push_cast;ring

lemma Signed.norm_le (D : Signed w h n x F) : taxi n F≤ n*radix h := by
  calc _ ≤ ∑ _i∈range n,radix h := sum_le_sum fun i hi => D.less (mem_range.mp hi)
       _ = _ := by simp

lemma conv_abs (D : Signed w h (2*d) x F) (E : Signed w h (n*(2*d)) y G)
    (H : Sparse d 1 F) (K : Sparse d n G) :
    taxi (n*(2*d)) (matconv d F G)≤(2*d*radix h)*(n*(2*d)*radix h) :=
  (matconv_norm H K).trans (Nat.mul_le_mul D.norm_le E.norm_le)

end PL01.Family.TwoQuery.Slate
