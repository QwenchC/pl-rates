import Papers.GroveRaw
open Finset
namespace PL01.Family.TwoQuery.Slate.Plane
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {f g : ℕ → ℕ}
variable {F G J K : ℕ → ℤ}

variable {A : Grid}
def atom (A : Grid) (x : ℕ) : Raw := ⟨x,center 512 192 (size A)⟩
lemma Field.atom (H : Field A x F) (S : Room A) :
    Raw.Bound (size A) (Plane.atom A x) F :=
  ⟨S.length,H.centered,(H.norm_le.trans (Nat.mul_le_mul_right _ S.length)).trans
    (by decide +kernel)⟩
lemma Field.add (H : Field A x F) (K : Field A y G) (S : Room A)
    (h : (linear A x y false).ok=true) :
    Field A (linear A x y false).data (fun i => F i+G i) := by
  have hb := ((H.atom S).plus (K.atom S)).signed
  have hx : spread 512 448 (size A) (((Plane.atom A x).plus (Plane.atom A y)).wide (size A))<
      radix 192 := of_decide_eq_true h
  rw [hb.spread_eq (Grid.limit_hi S.length)] at hx
  refine ⟨changeBase_ok (by decide) hb hx,?_⟩
  intro i hi he; simp only [H.pad _ hi he,K.pad _ hi he,zero_add]
lemma Field.sub (H : Field A x F) (K : Field A y G) (S : Room A)
    (h : (linear A x y true).ok=true) :
    Field A (linear A x y true).data (fun i => F i-G i) := by
  have hb := ((H.atom S).minus (K.atom S)).signed
  have he : ((Plane.atom A x).minus (Plane.atom A y)).wide (size A)=
      centered 512 448 (size A) x y := by
    simp only [Plane.atom,Raw.minus,Raw.wide,centered];omega
  rw [he] at hb
  have hx : spread 512 448 (size A) (centered 512 448 (size A) x y)<
      radix 192 := of_decide_eq_true h
  rw [hb.spread_eq (Grid.limit_hi S.length)] at hx
  refine ⟨changeBase_ok (by decide) hb hx,?_⟩
  intro i hi ht; simp only [H.pad _ hi ht,K.pad _ hi ht,sub_zero]

def prepare (A : Grid) (x : ℕ) := choose 512 192 (size A)
  (clean 512 192 (size A) x) (A.low A.n)
def expand (A : Grid) (x : ℕ) := trimF A (coeff 512 192 (clean 512 192 (size A) x))
lemma prepare_ok (S : Room A) (x : ℕ) : Field A (prepare A x) (expand A x) :=
  ⟨(clean_ok (by decide) _ _).choose (block_selector S),padded _ _⟩

end PL01.Family.TwoQuery.Slate.Plane
