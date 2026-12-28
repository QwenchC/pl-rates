import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}

def radix (w : ℕ) := 2^w
def lane (w z i : ℕ) := z/(radix w)^i%radix w
def encode (w n : ℕ) (f : ℕ → ℕ) := ∑ i∈range n, f i*(radix w)^i
structure Digits (w n z : ℕ) (f : ℕ → ℕ) : Prop where
  val : z=encode w n f
  bound : ∀ i< n,f i<radix w

lemma radix_pos (w : ℕ) : 0<radix w := by unfold radix;positivity
lemma encode_step (w n : ℕ) (f : ℕ → ℕ) :
    encode w (n+1) f=encode w n f+f n*(radix w)^n := sum_range_succ _ _
lemma encode_lt (h : ∀ i< n,f i<radix w) : encode w n f<(radix w)^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    have h0 := ih (fun i hi => h _ (Nat.lt_succ_of_lt hi))
    rw [encode_step,pow_succ']
    calc _ < radix w^n+f n*radix w^n := Nat.add_lt_add_right h0 _
         _ = (f n+1)*radix w^n := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ (h _ (Nat.lt_succ_self n))

lemma rep_mod (w n z : ℕ) : encode w n (lane w z)=z%(radix w)^n := by
  induction n with
  | zero => simp [encode,Nat.mod_one]
  | succ n ih =>
    rw [encode_step,ih,lane,Nat.mod_pow_succ,mul_comm (z/radix w^n%radix w)]
lemma by_lane (hz : z<(radix w)^n) : Digits w n z (lane w z) :=
  ⟨by rw [rep_mod,Nat.mod_eq_of_lt hz],fun _ _ => Nat.mod_lt _ (radix_pos _)⟩

namespace Digits
variable (D : Digits w n z f)
include D
lemma lt : z<radix w^n := D.val ▸ encode_lt D.bound
lemma mod_low {j : ℕ} (h : j≤ n) : z%radix w^j=encode w j f := by
  rw [D.val]
  have hf := D.bound
  clear D
  induction n,h using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (encode_lt hf)
  | succ l hl ih =>
    have hd := pow_dvd_pow (radix w) hl
    rw [encode_step,Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd _),
      add_zero,Nat.mod_mod]
    exact ih (fun i hi => hf _ (Nat.lt_succ_of_lt hi))
lemma get (hi : i< n) : lane w z i=f i := by
  have he := D.mod_low hi
  rw [Nat.mod_pow_succ,D.mod_low hi.le,encode_step] at he
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (radix_pos w) i)
  rw [mul_comm _ (f i)]
  exact Nat.add_left_cancel he
lemma eq (D' : Digits w n y g) (h : ∀ i< n,f i=g i) : z=y := by
  rw [D.val,D'.val]
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
end Digits

end PL01.Family.TwoQuery.Slate
