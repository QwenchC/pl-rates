import Papers.SlateGrid
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J : ℕ → ℤ}

structure Raw where
  p : ℕ
  m : ℕ
namespace Raw
def plus (a b : Raw) : Raw := ⟨a.p+b.p,a.m+b.m⟩
def minus (a b : Raw) : Raw := ⟨a.p+b.m,a.m+b.p⟩
def scalar (a : Raw) (n : ℕ) : Raw := ⟨n*a.p,n*a.m⟩
def val (a : Raw) : ℤ := (a.p:ℤ)-a.m
def wide (a : Raw) (n : ℕ) := centered 512 448 n a.p a.m
lemma plus_val (a b : Raw) : (plus a b).val=a.val+b.val := by
  simp [val,plus];ring
lemma minus_val (a b : Raw) : (minus a b).val=a.val-b.val := by
  simp [val,minus];ring
lemma scalar_val (a : Raw) (n : ℕ) : (scalar a n).val=n*a.val := by
  simp [val,scalar];ring
end Raw

def Grid.basic (A : Grid) (n x : ℕ) : Raw := ⟨x,A.bias n⟩
def Grid.times (A : Grid) (n x y : ℕ) : Raw :=
  ⟨x*y+A.bias 1*A.bias n,x*A.bias n+A.bias 1*y⟩

structure Raw.Bound (n : ℕ) (a : Raw) (F : ℕ → ℤ) : Prop where
  size : n≤65536
  eq : a.val=evalZ 512 n F
  bound : taxi n F≤radix 416

structure Raw.Safe (n : ℕ) (a : Raw) (F : ℕ → ℤ) : Prop where
  size : n≤65536
  eq : a.val=evalZ 512 n F
  bound : taxi n F<radix 448

variable {A : Grid} {a b : Raw}
lemma Grid.Holds.basic (D : A.Holds n x F) : Raw.Bound (A.cols n) (A.basic n x) F :=
  ⟨D.size,D.shift,D.norm.trans (by decide +kernel)⟩
lemma Grid.Holds.times (D : A.Holds 1 x F) (E : A.Holds n y G) :
    Raw.Bound (A.cols n) (A.times n x y) (matconv A.d F G) := by
  refine ⟨E.size,?_,?_⟩
  · have hs := D.toSigned
    rw [cols,one_mul] at hs
    have he := mult_eq hs E.toSigned D.sparse E.sparse
    have hc : A.bias 1 = center 512 192 (2*A.d) := by rw [bias,cols,one_mul]
    change ((x*y+A.bias 1*A.bias n:ℕ):ℤ)-((x*A.bias n+A.bias 1*y:ℕ):ℤ)=_
    rw [hc]
    exact he
  have he := D.norm
  rw [cols,one_mul] at he
  exact (matconv_norm D.sparse E.sparse).trans ((Nat.mul_le_mul he E.norm).trans (by decide +kernel))
lemma Raw.Bound.safe (D : Raw.Bound n a F) : Raw.Safe n a F :=
  ⟨D.size,D.eq,D.bound.trans_lt (by decide +kernel)⟩
lemma Raw.Bound.plus (D : Raw.Bound n a F) (E : Raw.Bound n b G) :
    Raw.Safe n (a.plus b) (fun i => F i+G i) :=
  ⟨D.size,by rw [plus_val,D.eq,E.eq,eval_sum],(taxi_add ..).trans_lt
    ((Nat.add_le_add D.bound E.bound).trans_lt (by decide +kernel))⟩
lemma Raw.Bound.minus (D : Raw.Bound n a F) (E : Raw.Bound n b G) :
    Raw.Safe n (a.minus b) (fun i => F i-G i) := by
  refine ⟨D.size,by rw [minus_val,D.eq,E.eq,eval_diff],?_⟩
  have he := taxi_add n F (fun i => -G i)
  have h : taxi n (fun i => -G i)=taxi n G := by simp [taxi]
  simp only [← sub_eq_add_neg,h] at he
  exact he.trans_lt ((Nat.add_le_add D.bound E.bound).trans_lt (by decide +kernel))
lemma Raw.Safe.signed (D : Raw.Safe n a F) : Signed 512 448 n (a.wide n) F := by
  apply centered_ok (by decide) D.eq
  intro i hi
  have h := (taxi_bound hi F).trans_lt D.bound
  omega

end PL01.Family.TwoQuery.Slate
