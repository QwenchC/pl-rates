import Papers.SlateJet
open Finset
namespace PL01.Family.TwoQuery.Slate
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J : ℕ → ℤ}
variable {A : Grid}

def single (k u i : ℕ) : ℤ := if i=k then u else 0

def Grid.pulse (A : Grid) (n k u : ℕ) := A.empty n+u*radix 512^k
def Grid.constant (A : Grid) (u e : ℕ) : Jet :=
  ⟨A.pulse 1 0 u,A.empty A.n,e,decide (u<radix 192)⟩
def Grid.clock (A : Grid) : Jet :=
  ⟨A.pulse 1 1 A.unit,A.empty A.n,0,decide (1<A.d ∧ A.unit<radix 192)⟩
def Grid.axis (A : Grid) (i : ℕ) : Jet :=
  ⟨A.empty 1,A.pulse A.n (i*(2*A.d)) A.unit,0,decide (i<A.n ∧ A.unit<radix 192)⟩
def Grid.nat (A : Grid) (u : ℕ) := A.constant (A.unit*u) 0
def Grid.rat (A : Grid) (u v : ℕ) := A.constant (A.unit*u/v) 1

lemma single_encode (hk : k< n) (w u : ℕ) :
    evalZ w n (single k u)=(u:ℤ)*radix w^k := by
  have h : k∈range n := mem_range.mpr hk
  rw [evalZ,sum_eq_single_of_mem k h]
  · simp [single]
  intro i hi he
  simp [single,he]

lemma single_sparse (k u : ℕ) (hk : k%(2*d)<d) (n : ℕ) : Sparse d n (single k u) := by
  intro i hi j hj hu
  have h : i*(2*d)+j≠k := by
    intro he
    rw [← he,row_mod i _ j hj] at hk
    omega
  simp [row,single,h]

lemma Grid.hold_pulse (hc : A.cols n≤65536) (hk : k<A.cols n)
    (hd : k%(2*A.d)<A.d) (hu : u<radix 192) :
    A.Holds n (A.pulse n k u) (single k u) := by
  refine ⟨⟨by decide,?_,?_⟩,hc,single_sparse _ _ hd _⟩
  · rw [pulse,empty,bias,center,single_encode hk]
    push_cast
    ring
  intro i hi;unfold single
  split <;> omega

end PL01.Family.TwoQuery.Slate
