import Papers.SlateTiles
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J : ℕ → ℤ}

/-- The size guard prevents carries *before* testing the result.
The binary scale may be varied without changing the positional radix. -/
structure Grid where
  d : ℕ
  n : ℕ
  bits : ℕ

namespace Grid
def unit (A : Grid) := radix A.bits
def cols (A : Grid) (n : ℕ) := n*(2*A.d)
def bias (A : Grid) (n : ℕ) := center 512 192 (A.cols n)
def low (A : Grid) (n : ℕ) := band 512 (2*A.d) A.d n
def empty (A : Grid) (n : ℕ) := A.bias n
def magnitude (A : Grid) (n x : ℕ) := spread 512 192 (A.cols n) x
def packed (A : Grid) (n x : ℕ) :=
  choose 512 192 (A.cols n) (clean 512 192 (A.cols n) x) (A.low n)
def data (A : Grid) (n x : ℕ) := keep (below (2*A.d) A.d)
  (coeff 512 192 (clean 512 192 (A.cols n) x))

structure Small (A : Grid) : Prop where
  deg : 0<A.d
  channels : 0<A.n
  length : A.cols A.n≤65536
  scale : A.bits≤192

structure Holds (A : Grid) (n x : ℕ) (F : ℕ → ℤ) : Prop extends
    Signed 512 192 (A.cols n) x F where
  size : A.cols n≤65536
  sparse : Sparse A.d n F

variable {A : Grid}
lemma limit_lo (h : n≤65536) : n*(2*radix 192)<radix 512-1 :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (by decide +kernel)
lemma limit_hi (h : n≤65536) : n*(2*radix 448)<radix 512-1 :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (by decide +kernel)
lemma Small.single (H : A.Small) : A.cols 1≤65536 :=
  le_trans (Nat.mul_le_mul_right _ H.channels) H.length
lemma Small.selector (H : A.Small) (n : ℕ) :
    Selector 512 (A.cols n) (A.low n) (below (2*A.d) A.d) :=
  band_ok (by decide) (Nat.mul_pos two_pos H.deg) (by omega) n

lemma Small.load (H : A.Small) (hc : A.cols n≤65536) (x : ℕ) :
    A.Holds n (A.packed n x) (A.data n x) :=
  ⟨(clean_ok (by decide) _ _).choose (H.selector n),hc,sparse_keep _ _ _⟩
lemma zero (hc : A.cols n≤65536) : A.Holds n (A.empty n) (fun _ => 0) := by
  refine ⟨⟨by decide,?_,fun _ _ => by decide +kernel⟩,hc,fun _ _ _ _ _ => rfl⟩
  simp [empty,bias,center,evalZ]
lemma Holds.mag (H : A.Holds n x F) : A.magnitude n x=taxi (A.cols n) F :=
  H.spread_eq (limit_lo H.size)
lemma Holds.norm (H : A.Holds n x F) : taxi (A.cols n) F≤radix 208 :=
  H.norm_le.trans (Nat.mul_le_mul_right _ H.size)
lemma Holds.shift (H : A.Holds n x F) : (x:ℤ)-A.bias n=evalZ 512 (A.cols n) F :=
  H.centered
end Grid

end PL01.Family.TwoQuery.Slate
