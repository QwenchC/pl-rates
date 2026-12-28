import Papers.SlateDigits
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}

def repeatOnes (w n : ℕ) := (radix w^n-1)/(radix w-1)
lemma radix_gt (hw : 0<w) : 1<radix w := Nat.one_lt_two_pow hw.ne'
lemma radix_mono (h : a≤b) : radix a≤radix b := Nat.pow_le_pow_right (by decide) h
lemma radix_lt (h : a<b) : radix a<radix b := Nat.pow_lt_pow_right (by decide) h
lemma radix_add (a b : ℕ) : radix (a+b)=radix a*radix b := pow_add _ _ _
lemma ones_eq (w n : ℕ) : (radix w-1)*encode w n (fun _ => 1)+1=radix w^n := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    rw [encode_step,one_mul,mul_add,add_right_comm,ih,pow_succ',
      ← one_add_mul,add_comm 1,Nat.sub_add_cancel (show 1≤radix w from radix_pos w)]
lemma ones (hw : 0<w) (n : ℕ) : Digits w n (repeatOnes w n) (fun _ => 1) := by
  refine ⟨?_,fun _ _ => radix_gt hw⟩
  rw [repeatOnes,← ones_eq,add_tsub_cancel_right,Nat.mul_div_cancel_left _
    (Nat.sub_pos_of_lt (radix_gt hw))]
lemma radix_mod (w : ℕ) : radix w ≡ 1 [MOD radix w-1] := by
  let x := radix w-1
  have e : radix w=x+1 := (Nat.sub_add_cancel (radix_pos w)).symm
  change radix w ≡ 1 [MOD x]
  rw [e,Nat.ModEq,add_comm]
  exact Nat.add_mod_right _ _

def weight (w z : ℕ) := z%(radix w-1)
lemma Digits.weight_eq (D : Digits w n z f) (_hw : 0<w) (hs : ∑ i∈range n,f i<radix w-1) :
    weight w z=∑ i∈range n,f i := by
  have h : encode w n f ≡ ∑ i∈range n,f i [MOD radix w-1] := by
    clear D hs
    induction n with
    | zero => simp [encode,Nat.ModEq]
    | succ i ih =>
      rw [encode_step,sum_range_succ]
      have he := (radix_mod w).pow i
      rw [one_pow] at he
      exact ih.add (by simpa using he.mul_left (f i))
  rw [weight,D.val,(show encode w n f%(radix w-1)=(∑ i∈range n,f i)%(radix w-1) from h),
    Nat.mod_eq_of_lt hs]

end PL01.Family.TwoQuery.Slate
