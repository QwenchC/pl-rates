import Papers.SlateSelect
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}

lemma sum_rows {α : Type*} [AddCommMonoid α] (k n : ℕ) (f : ℕ → α) :
    ∑ i∈range (n*k), f i = ∑ i∈range n, ∑ j∈range k, f (i*k+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

def band (w k d n : ℕ) := repeatOnes w d*repeatOnes (w*k) n
def below (k d i : ℕ) : ℕ := if i%k<d then 1 else 0
lemma row_mod (i k j : ℕ) (h : j<k) : (i*k+j)%k=j := by
  rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
lemma row_div (i k j : ℕ) (h : j<k) : (i*k+j)/k=i := by
  rw [add_comm,Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt h),Nat.div_eq_of_lt h,zero_add]

lemma prefix_sum {α : Type*} [AddCommMonoid α] (hd : d≤k) (f : ℕ → α) :
    ∑ i∈range k, (if i<d then f i else 0)=∑ i∈range d,f i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [sum_range_add]
  have hh : (∑ j∈range m,if d+j<d then f (d+j) else 0)=0 :=
    sum_eq_zero (fun _ _ => ite_eq_right (by omega))
  rw [hh,add_zero]
  exact sum_congr rfl fun _ hi => ite_eq_left (mem_range.mp hi)

lemma band_ok (hw : 0<w) (hk : 0<k) (hd : d≤k) (n : ℕ) :
    Selector w (n*k) (band w k d n) (below k d) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [band,(ones hw d).val,(ones (Nat.mul_pos hw hk) n).val,encode,encode,encode,
      sum_rows,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [sum_mul]
    symm
    calc _ = ∑ j∈range k,(if j<d then (1*radix w^j)*(1*radix (w*k)^i) else 0) := by
           apply sum_congr rfl
           intro j hj
           rw [below,row_mod _ _ _ (mem_range.mp hj),pow_add,mul_comm i k,pow_mul,
             show radix (w*k)=(radix w)^k from pow_mul _ _ _]
           split <;> ring
         _ = _ := prefix_sum hd (fun j => (1*radix w^j)*(1*radix (w*k)^i))
  · intro i hi
    unfold below
    split <;> exact Nat.lt_of_le_of_lt (by decide : _≤1) (radix_gt hw)
  intro i hi;unfold below;split <;> decide

end PL01.Family.TwoQuery.Slate
