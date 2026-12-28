import Papers.SlateRaw
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J : ℕ → ℤ}
variable {A : Grid}

structure Piece where
  data : ℕ
  err : ℕ
  ok : Bool

def Grid.reduce (A : Grid) (n : ℕ) (a : Raw) : Piece :=
  let len := A.cols n
  let mask := A.low n
  let x := a.wide len
  ⟨trim 512 448 192 A.bits len x mask,cost 512 448 A.bits len x mask,
    decide (spread 512 448 len x<radix (192+A.bits))⟩

def Grid.direct (A : Grid) (n : ℕ) (a : Raw) : Piece :=
  let len := A.cols n
  let x := a.wide len
  ⟨changeBase 512 448 192 len x,0,decide (spread 512 448 len x<radix 192)⟩

def Grid.round (A : Grid) (F : ℕ → ℤ) :=
  rounded A.bits (below (2*A.d) A.d) F

namespace Grid
variable {u : Raw}
lemma Small.rounding (H : A.Small) (D : Raw.Safe (A.cols n) u F)
    (h : (A.reduce n u).ok=true) :
    A.Holds n (A.reduce n u).data (A.round F) ∧
    taxi (A.cols n) (fun i => F i-A.unit*A.round F i)≤(A.reduce n u).err*A.unit := by
  have hs : 192+A.bits<512 := by have := H.scale;omega
  have hb : spread 512 448 (A.cols n) (u.wide (A.cols n))<radix (192+A.bits) :=
    of_decide_eq_true h
  exact ⟨⟨D.signed.trim (H.selector _) hs hb (limit_hi D.size),D.size,
    sparse_keep _ _ _⟩,D.signed.error (H.selector _) (limit_hi D.size) A.bits⟩

lemma direct_ok (D : Raw.Safe (A.cols n) u F) (hs : Sparse A.d n F)
    (h : (A.direct n u).ok=true) : A.Holds n (A.direct n u).data F := by
  have hb : spread 512 448 (A.cols n) (u.wide (A.cols n))<radix 192 := of_decide_eq_true h
  rw [D.signed.spread_eq (limit_hi D.size)] at hb
  exact ⟨changeBase_ok (by decide) D.signed hb,D.size,hs⟩

def plus (A : Grid) (n x y : ℕ) := A.direct n ((A.basic n x).plus (A.basic n y))
def minus (A : Grid) (n x y : ℕ) := A.direct n ((A.basic n x).minus (A.basic n y))
def product (A : Grid) (x y : ℕ) := A.reduce 1 (A.times 1 x y)
def combine (A : Grid) (x y u v : ℕ) := A.reduce A.n ((A.times A.n x v).plus (A.times A.n y u))
lemma Holds.plus (D : A.Holds n x F) (E : A.Holds n y G)
    (h : (A.plus n x y).ok=true) : A.Holds n (A.plus n x y).data (fun i => F i+G i) := by
  refine direct_ok (D.basic.plus E.basic) ?_ h
  intro i hi j hj hj'
  exact (congrArg₂ (·+·) (D.sparse i hi j hj hj') (E.sparse i hi j hj hj')).trans (by simp)
lemma Holds.minus (D : A.Holds n x F) (E : A.Holds n y G)
    (h : (A.minus n x y).ok=true) : A.Holds n (A.minus n x y).data (fun i => F i-G i) := by
  refine direct_ok (D.basic.minus E.basic) ?_ h
  intro i hi j hj hj'
  exact (congrArg₂ (·-·) (D.sparse i hi j hj hj') (E.sparse i hi j hj hj')).trans (by simp)
end Grid

end PL01.Family.TwoQuery.Slate
