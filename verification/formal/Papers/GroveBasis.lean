import Papers.SlateSeed
open Finset
namespace PL01.Family.TwoQuery.Slate.Plane
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J K : ℕ → ℤ}

def lim (A : Grid) := A.cols A.n
def size (A : Grid) := 2*lim A
def mask (A : Grid) (i : ℕ) := if i<lim A then below (2*A.d) A.d i else 0
def trimF (A : Grid) := keep (mask A)
structure Room (A : Grid) : Prop where
  d : 0<A.d
  n : 0<A.n
  length : size A≤65536
  bits : A.bits≤192

def Pad (A : Grid) (F : ℕ → ℤ) := ∀ i< size A,mask A i=0 → F i=0
structure Field (A : Grid) (x : ℕ) (F : ℕ → ℤ) : Prop extends Signed 512 192 (size A) x F where
  pad : Pad A F

variable {A : Grid}
lemma padded (A : Grid) (F : ℕ → ℤ) : Pad A (trimF A F) := by
  intro i hi h;unfold trimF keep;rw [ite_eq_left h]
lemma block_selector (S : Room A) : Selector 512 (size A) (A.low A.n) (mask A) := by
  have M := band_ok (w:=512) (by decide) (Nat.mul_pos two_pos S.d)
    (show A.d≤2*A.d by omega) A.n
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [Grid.low,M.val,encode,encode]
    symm
    calc _ = ∑ i∈range (size A),if i<lim A then below (2*A.d) A.d i*radix 512^i else 0 := by
           apply sum_congr rfl;intro i hi;unfold mask;split <;>simp
         _ = _ := prefix_sum (show lim A≤ size A by rw [size];omega)
           (fun i => below (2*A.d) A.d i*radix 512^i)
  · intro i hi; unfold mask below
    split_ifs <;> decide +kernel
  intro i hi;unfold mask below;split_ifs <;> decide

lemma Pad.high (H : Pad A F) (i : ℕ) (hi : i< size A) (hk : lim A≤ i) : F i=0 :=
  H i hi (ite_eq_right (not_lt.mpr hk))
lemma Pad.low (H : Pad A F) (hi : i<lim A) (hf : F i≠0) : i%(2*A.d)<A.d := by
  by_contra he
  have hh : i< size A := by unfold size;omega
  exact hf (H _ hh (by rw [mask,ite_eq_left hi,below,ite_eq_right he]))

lemma Pad.value (H : Pad A F) (w : ℕ) :
    evalZ w (size A) F=evalZ w (lim A) F := by
  unfold size
  apply strip
  intro i hi hk
  rw [H.high i hi hk,zero_mul]
lemma Pad.mag (H : Pad A F) : taxi (size A) F=taxi (lim A) F := by
  unfold size
  apply strip
  intro i hi hk
  rw [H.high i hi hk];rfl

end PL01.Family.TwoQuery.Slate.Plane
