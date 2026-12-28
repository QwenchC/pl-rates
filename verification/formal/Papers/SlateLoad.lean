import Papers.SlateSelect
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J : ℕ → ℤ}

def clean (w h n x : ℕ) := x &&& ((2*radix h-1)*repeatOnes w n)
def coeff (w h x i : ℕ) := (lane w x i:ℤ)-radix h
lemma clean_ok (hh : h<w) (n x : ℕ) :
    Signed w h n (clean w h n x) (coeff w h (clean w h n x)) := by
  have hv := two_radix hh
  have hd := radix_pos h
  have he := (ones (Nat.zero_lt_of_lt hh) n).times (2*radix h-1)
    (fun _ _ => by rw [mul_one];omega)
  apply signed_of_digs hh (by_lane (Nat.and_le_right.trans_lt he.lt))
  intro i hi
  rw [lane_and,he.get hi,mul_one]
  exact lt_of_le_of_lt Nat.and_le_right (by omega)

def trim (w b h k n x m : ℕ) :=
  choose w h n (quant w h k n (changeBase w b (h+k) n x)) m
def discarded (w b n x m : ℕ) :=
  spread w b n (choose w b n x (invert w n m))
def cost (w b k n x m : ℕ) := discarded w b n x m/radix k+1+n
def rounded (k : ℕ) (f : ℕ → ℕ) (F : ℕ → ℤ) := keep f (quantZ k F)

lemma Signed.trim (D : Signed w b n x F) (M : Selector w n m f)
    (h₁ : h+k<w) (h₂ : spread w b n x<radix (h+k)) (hw : n*(2*radix b)<radix w-1) :
    Signed w h n (Slate.trim w b h k n x m) (rounded k f F) := by
  rw [D.spread_eq hw] at h₂
  exact (quant_ok (changeBase_ok h₁ D h₂)).choose M

lemma Signed.discard (D : Signed w b n x F) (M : Selector w n m f)
    (hw : n*(2*radix b)<radix w-1) :
    discarded w b n x m=taxi n (keep (fun i => 1-f i) F) :=
  (D.choose (M.inv (Nat.zero_lt_of_lt D.wide))).spread_eq hw

lemma cut_error_single (k : ℕ) (F : ℕ → ℤ) (i : ℕ) (hi : f i≤1) :
    (F i-radix k*rounded k f F i).natAbs≤(keep (fun i => 1-f i) F i).natAbs+radix k := by
  rcases (by omega : f i=0 ∨ f i=1) with h|h
  · simp [rounded,keep,h]
  simpa [rounded,keep,h] using (quant_error k F i).le

lemma Signed.error (D : Signed w b n x F) (M : Selector w n m f)
    (hw : n*(2*radix b)<radix w-1) (k : ℕ) :
    taxi n (fun i => F i-radix k*rounded k f F i)≤cost w b k n x m*radix k := by
  let G := keep (fun i => 1-f i) F
  calc _ ≤ ∑ i∈range n, ((G i).natAbs+radix k) :=
             sum_le_sum (fun i hi => cut_error_single _ _ _ (M.small _ (mem_range.mp hi)))
       _ = taxi n G+n*radix k := by simp [sum_add_distrib,taxi]
       _ ≤ _ := by
         rw [cost,D.discard M hw,add_mul,mul_comm (_+1) (radix k)]
         exact Nat.add_le_add_right (Nat.lt_mul_div_succ _ (radix_pos _)).le _

end PL01.Family.TwoQuery.Slate
