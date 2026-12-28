import Papers.SlateDigits
import Mathlib.Data.Nat.Bitwise
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}

lemma digits_of_get (hz : z<radix w^n) (hf : ∀ i< n,lane w z i=f i) : Digits w n z f := by
  constructor
  · rw [(by_lane hz).val]
    exact sum_congr rfl (fun i hi => by rw [hf _ (mem_range.mp hi)])
  intro i hi;rw [← hf _ hi]; exact Nat.mod_lt _ (radix_pos _)
lemma test_lane (w z i j : ℕ) :
    (lane w z i).testBit j=(decide (j<w) && z.testBit (w*i+j)) := by
  rw [lane,radix,← pow_mul,← Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
lemma lane_and (w x y i : ℕ) :
    lane w (x &&& y) i=(lane w x i &&& lane w y i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [test_lane,Nat.testBit_and]
  cases decide (j<w) <;> simp
lemma lane_shift (hh : h+k≤w) (hb : lane w y i<2^k) (x : ℕ) :
    lane w ((x>>>h) &&& y) i=((lane w x i>>>h) &&& lane w y i) := by
  rw [lane_and]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and,Nat.testBit_and]
  rcases lt_or_ge j k with h'|h'
  · rw [test_lane,Nat.testBit_shiftRight,Nat.testBit_shiftRight,test_lane w x i (h+j),
      show h+(w*i+j)=w*i+(h+j) by omega,decide_eq_true (by omega : j<w),
      decide_eq_true (by omega : h+j<w)]
  have he : lane w y i<2^j := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) h')
  simp only [Nat.testBit_eq_false_of_lt he,Bool.and_false]

namespace Digits
variable (D : Digits w n x f)
include D
lemma mask (M : Digits w n y g) : Digits w n (x &&& y) (fun i => f i &&& g i) := by
  apply digits_of_get (lt_of_le_of_lt Nat.and_le_left D.lt)
  intro i hi
  rw [lane_and,D.get hi,M.get hi]
lemma filterBits (M : Digits w n y g) (hh : h+k≤w) (hb : ∀ i< n,g i<2^k) :
    Digits w n ((x>>>h) &&& y) (fun i => (f i>>>h) &&& g i) := by
  apply digits_of_get (lt_of_le_of_lt Nat.and_le_right M.lt)
  intro i hi
  rw [lane_shift hh (by rw [M.get hi]; exact hb _ hi),D.get hi,M.get hi]
lemma times (k : ℕ) (hb : ∀ i< n,k*f i<radix w) : Digits w n (k*x) (fun i => k*f i) := by
  refine ⟨?_,hb⟩
  rw [D.val,encode,encode,mul_sum]
  exact sum_congr rfl (fun _ _ => (mul_assoc ..).symm)
lemma add (M : Digits w n y g) (hb : ∀ i< n,f i+g i<radix w) :
    Digits w n (x+y) (fun i => f i+g i) := by
  refine ⟨?_,hb⟩
  rw [D.val,M.val,encode,encode,encode,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => (add_mul ..).symm)
lemma scaleDown (hh : ∀ i< n,2^h∣f i) :
    Digits w n (x>>>h) (fun i => f i/2^h) := by
  rw [Nat.shiftRight_eq_div_pow]
  refine ⟨?_,fun i hi => lt_of_le_of_lt (Nat.div_le_self ..) (D.bound i hi)⟩
  have he : x=2^h*encode w n (fun i => f i/2^h) := by
    rw [D.val,encode,encode,mul_sum]
    exact sum_congr rfl fun i hi => by
      rw [← mul_assoc,Nat.mul_div_cancel' (hh _ (mem_range.mp hi))]
  rw [he,Nat.mul_div_cancel_left _ (by positivity)]
end Digits

end PL01.Family.TwoQuery.Slate
