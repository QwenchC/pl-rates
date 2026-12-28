import Papers.SlatePositive
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J : ℕ → ℤ}

def evalZ (w n : ℕ) (F : ℕ → ℤ) := ∑ i∈range n,F i*(radix w:ℤ)^i
def bump (h : ℕ) (F : ℕ → ℤ) (i : ℕ) := ((radix h:ℤ)+F i).toNat
def taxi (n : ℕ) (F : ℕ → ℤ) := ∑ i∈range n,(F i).natAbs

structure Signed (w h n x : ℕ) (F : ℕ → ℤ) : Prop where
  wide : h<w
  value : (x:ℤ)=evalZ w n F+(radix h:ℤ)*repeatOnes w n
  limits : ∀ i< n,-(radix h:ℤ)≤F i ∧ F i<(radix h:ℤ)

lemma bump_eval (hh : h<w) (hf : ∀ i< n,-(radix h:ℤ)≤F i) :
    (encode w n (bump h F) : ℤ)=evalZ w n F+(radix h:ℤ)*repeatOnes w n := by
  rw [(ones (Nat.zero_lt_of_lt hh) n).val,encode,evalZ,encode]
  push_cast
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h₁ : 0≤(radix h:ℤ)+F i := by have := hf _ (mem_range.mp hi);omega
  rw [bump,Int.toNat_of_nonneg h₁]
  ring
lemma two_radix (hh : h<w) : 2*radix h≤radix w := by
  rw [mul_comm,show radix h*2=radix (h+1) by rw [radix_add];rfl]
  exact radix_mono hh
namespace Signed
variable (D : Signed w h n x F)
include D

lemma limit (i : ℕ) (hi : i< n) : bump h F i<2*radix h := by
  unfold bump
  have := D.limits _ hi
  omega
lemma digs : Digits w n x (bump h F) := by
  refine ⟨?_,fun i hi => (D.limit i hi).trans_le (two_radix D.wide)⟩
  apply Int.ofNat_injective
  exact D.value.trans (bump_eval D.wide (fun i hi => (D.limits i hi).1)).symm
lemma get (hi : i< n) : (lane w x i:ℤ)-(radix h:ℤ)=F i := by
  rw [D.digs.get hi,bump]
  have := D.limits _ hi
  omega
lemma less (hi : i< n) : (F i).natAbs≤radix h := by
  have := D.limits _ hi
  omega
end Signed

lemma signed_of_digs (hh : h<w) (D : Digits w n x f) (hf : ∀ i< n,f i<2*radix h) :
    Signed w h n x (fun i => (f i:ℤ)-radix h) := by
  refine ⟨hh,?_,?_⟩
  · rw [← bump_eval hh (fun i _ => by omega),D.val]
    apply congrArg Int.ofNat
    exact sum_congr rfl (fun _ _ => by simp [bump])
  intro i hi; have := hf _ hi; omega

end PL01.Family.TwoQuery.Slate
