import Papers.SlateMask
import Papers.SlateOnes
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}

def flag (w h n z : ℕ) := ((z>>>h) &&& repeatOnes w n)
def above (w h n z : ℕ) := z &&& ((radix h-1)*flag w h n z)
def spread (w h n z : ℕ) := (2*weight w (above w h n z)+n*radix h)-weight w z

lemma sign_one (ha : a<2*radix h) :
    ((a>>>h) &&& 1)=if a<radix h then 0 else 1 := by
  rw [Nat.shiftRight_eq_div_pow,← radix]
  split
  next H => rw [Nat.div_eq_of_lt H];rfl
  next H =>
    have he : a/radix h=1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using le_of_not_gt H
      exact ha
    rw [he];rfl
lemma positive_one (ha : a<2*radix h) :
    (a &&& ((radix h-1)*(if a<radix h then 0 else 1)))=a-radix h := by
  split
  next H => rw [mul_zero,Nat.and_zero,Nat.sub_eq_zero_of_le H.le]
  next H =>
    rw [mul_one,radix,Nat.and_two_pow_sub_one_eq_mod]
    rw [radix] at H ha
    exact Nat.mod_eq_sub_mod (le_of_not_gt H) |>.trans (Nat.mod_eq_of_lt (by omega))

lemma Digits.above (D : Digits w n z f) (hh : h<w) (hf : ∀ i< n,f i<2*radix h) :
    Digits w n (Slate.above w h n z) (fun i => f i-radix h) := by
  have hd := D.filterBits (ones (Nat.zero_lt_of_lt hh) n) (k:=1) hh
    (fun _ _ => by decide)
  have ht : ∀ i< n,(radix h-1)*((f i>>>h) &&& 1)<radix w := by
    intro i hi
    rw [sign_one (hf i hi)]
    split <;> simp <;> have := radix_lt hh <;> omega
  have hx := D.mask (hd.times _ ht)
  apply digits_of_get hx.lt
  intro i hi
  rw [hx.get hi,sign_one (hf _ hi),positive_one (hf _ hi)]

end PL01.Family.TwoQuery.Slate
