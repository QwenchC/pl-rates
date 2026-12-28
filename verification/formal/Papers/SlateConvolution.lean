import Papers.SlateTile
import Papers.SlateLoad
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J : ℕ → ℤ}

def conv (d : ℕ) (F G : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i∈range d, ∑ j∈range d,if i+j=k then F i*G j else 0

lemma conv_sum {α : Type*} [AddCommMonoid α] (d : ℕ) (f : ℕ → ℕ → α) :
    (∑ k∈range (2*d),∑ i∈range d,∑ j∈range d,if i+j=k then f i j else 0)=
    ∑ i∈range d,∑ j∈range d,f i j := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  have hs : i+j∈range (2*d) := mem_range.mpr (by
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega)
  simp [sum_ite_eq,hs]

lemma conv_eval {R : Type*} [CommRing R] (d : ℕ) (F G : ℕ → ℤ) (v : R) :
    (∑ k∈range (2*d),(conv d F G k:R)*v^k)=
    (∑ i∈range d,(F i:R)*v^i)*(∑ j∈range d,(G j:R)*v^j) := by
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [← conv_sum d (fun i j => (F i:R)*v^i*((G j:R)*v^j))]
  apply sum_congr rfl
  intro k hk
  simp only [conv,Int.cast_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  split
  next he => rw [← he,Int.cast_mul,pow_add];ring
  simp

lemma abs_sum (n : ℕ) (F : ℕ → ℤ) : (∑ i∈range n,F i).natAbs≤ taxi n F := by
  unfold taxi
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right ih _)
lemma conv_bound (d : ℕ) (F G : ℕ → ℤ) :
    taxi (2*d) (conv d F G)≤ taxi d F*taxi d G := by
  rw [taxi,taxi,taxi,sum_mul]
  simp_rw [mul_sum]
  rw [← conv_sum d (fun i j => (F i).natAbs*(G j).natAbs)]
  apply sum_le_sum
  intro k hk
  unfold conv
  apply (abs_sum _ _).trans
  apply sum_le_sum
  intro i hi
  apply (abs_sum _ _).trans
  apply sum_le_sum
  intro j hj
  by_cases h : i+j=k <;> simp [h,Int.natAbs_mul]

end PL01.Family.TwoQuery.Slate
