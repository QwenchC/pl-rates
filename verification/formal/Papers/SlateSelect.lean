import Papers.SlateShift
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J : ℕ → ℤ}

structure Selector (w n m : ℕ) (f : ℕ → ℕ) : Prop extends Digits w n m f where
  small : ∀ i< n,f i≤1
def invert (w n m : ℕ) := repeatOnes w n-m
def choose (w h n x m : ℕ) := (x &&& ((2*radix h-1)*m))+radix h*invert w n m
def keep (f : ℕ → ℕ) (F : ℕ → ℤ) (i : ℕ) := if f i=0 then 0 else F i

lemma Selector.inv (M : Selector w n m f) (hw : 0<w) :
    Selector w n (invert w n m) (fun i => 1-f i) := by
  have he : m+encode w n (fun i => 1-f i)=repeatOnes w n := by
    rw [M.val,(ones hw n).val,encode,encode,encode,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← add_mul,Nat.add_sub_of_le (M.small i (mem_range.mp hi))]
  refine ⟨⟨?_,fun _ _ => lt_of_le_of_lt (Nat.sub_le ..) (radix_gt hw)⟩,
    fun _ _ => Nat.sub_le ..⟩
  rw [invert,← he,Nat.add_sub_cancel_left]
lemma Selector.test (M : Selector w n m f) (hi : i< n) : f i=0 ∨ f i=1 := by
  have := M.small i hi;omega
lemma keep_small (hf : f i≤1)
    (hl : -(radix h:ℤ)≤F i ∧ F i<(radix h:ℤ)) :
    (bump h F i &&& ((2*radix h-1)*f i))+radix h*(1-f i)=bump h (keep f F) i := by
  rcases (by omega : f i=0 ∨ f i=1) with he|he
  · simp [he,bump,keep]
  have hu : bump h F i<2*radix h := by unfold bump;omega
  rw [he,mul_one,Nat.sub_self,mul_zero,add_zero,
    show 2*radix h=2^(h+1) by rw [pow_succ',radix],
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by rw [pow_succ'];exact hu)]
  simp [keep,bump,he]
lemma Signed.choose (D : Signed w h n x F) (M : Selector w n m f) :
    Signed w h n (Slate.choose w h n x m) (keep f F) := by
  have hh := D.wide
  have hs := two_radix hh
  have hl := radix_lt hh
  have hd := D.digs.mask (M.toDigits.times (2*radix h-1) (by
    intro i hi
    rcases M.test hi with h|h <;> rw [h] <;> simp <;> have := radix_pos w <;> omega))
  have ht := (M.inv (Nat.zero_lt_of_lt hh)).toDigits.times (radix h)
    (fun i hi => by rcases M.test hi with h|h <;> rw [h] <;> simp [hl,radix_pos])
  have h0 (i : ℕ) (hi : i< n) : -(radix h:ℤ)≤keep f F i ∧ keep f F i<(radix h:ℤ) := by
    unfold keep
    split
    · have := radix_pos h;omega
    exact D.limits i hi
  have hv := hd.add ht (by
    intro i hi
    rw [keep_small (M.small _ hi) (D.limits _ hi)]
    unfold bump
    have := h0 i hi;omega)
  have he : Digits w n (Slate.choose w h n x m) (bump h (keep f F)) := by
    apply digits_of_get hv.lt
    intro i hi
    rw [hv.get hi]
    exact keep_small (M.small _ hi) (D.limits _ hi)
  exact ⟨hh,by rw [he.val,bump_eval hh (fun _ hi => (h0 _ hi).1)],h0⟩

end PL01.Family.TwoQuery.Slate
