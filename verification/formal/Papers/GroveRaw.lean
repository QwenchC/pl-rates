import Papers.GroveBasis
open Finset
namespace PL01.Family.TwoQuery.Slate.Plane
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J K : ℕ → ℤ}

variable {A : Grid}
def prod (A : Grid) (x y : ℕ) : Raw :=
  let b := center 512 192 (size A)
  ⟨x*y+b*b,x*b+b*y⟩
def pair (A : Grid) (x y : ℕ) : Piece :=
  let n := size A
  let u := (prod A x y).wide n
  let m := A.low A.n
  ⟨trim 512 448 192 A.bits n u m,cost 512 448 A.bits n u m,
    decide (spread 512 448 n u<radix (192+A.bits))⟩
def linear (A : Grid) (x y : ℕ) (neg : Bool) : Piece :=
  let w := center 512 192 (size A)
  let u := if neg then centered 512 448 (size A) x y
    else centered 512 448 (size A) (x+y) (w+w)
  ⟨changeBase 512 448 192 (size A) u,0,decide (spread 512 448 (size A) u<radix 192)⟩

lemma Field.bound (H : Field A x F) (S : Room A) : taxi (lim A) F≤radix 208 := by
  rw [← H.pad.mag]
  exact H.norm_le.trans ((Nat.mul_le_mul_right _ S.length).trans (by decide +kernel))
lemma Field.mul (H : Field A x F) (K : Field A y G) (S : Room A) :
    Raw.Safe (size A) (prod A x y) (conv (lim A) F G) := by
  refine ⟨S.length,?_,?_⟩
  · have he := conv_eval (lim A) F G (radix 512:ℤ)
    simp only [Int.cast_id] at he
    change evalZ 512 (size A) _=evalZ 512 (lim A) F*evalZ 512 (lim A) G at he
    rw [he,← H.pad.value,← K.pad.value,← H.centered,← K.centered]
    simp only [Raw.val,prod,Nat.cast_add,Nat.cast_mul]
    ring
  exact (conv_bound _ _ _).trans_lt ((Nat.mul_le_mul (H.bound S) (K.bound S)).trans_lt
    (by decide +kernel))

lemma Field.pair (H : Field A x F) (K : Field A y G) (S : Room A)
    (h : (Plane.pair A x y).ok=true) :
    let q := conv (lim A) F G
    let p := rounded A.bits (mask A) q
    Field A (Plane.pair A x y).data p ∧
    taxi (size A) (fun i => q i-A.unit*p i)≤(Plane.pair A x y).err*A.unit := by
  have hh := (H.mul K S).signed
  have hw : 192+A.bits<512 := by have := S.bits;omega
  exact ⟨⟨hh.trim (block_selector S) hw (of_decide_eq_true h)
    (Grid.limit_hi S.length),padded _ _⟩,
    hh.error (block_selector S) (Grid.limit_hi S.length) A.bits⟩

end PL01.Family.TwoQuery.Slate.Plane
