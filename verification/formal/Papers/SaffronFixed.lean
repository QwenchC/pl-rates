import Family.RWall
/-! Fixed denominator real enclosures. Every arithmetic step uses integer comparisons
and carries a proof in the kernel. The intended scale is independent of the input. -/
open Real Set Filter
noncomputable section
namespace PL01.Family.FineBounds
variable {x y : ℝ} {a b c d e f : ℤ}

def D : ℤ := 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
lemma plus : (0:ℝ) < (D:ℝ) := by norm_num [D]
def q (a : ℤ) : ℝ := (a:ℝ)/D
structure Box (x : ℝ) (a b : ℤ) : Prop where
  lo : q a ≤ x
  hi : x ≤ q b
lemma ord (h : a ≤ b) : q a ≤ q b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) plus.le
lemma strict (h : a < b) : q a < q b :=
  div_lt_div_of_pos_right (by exact_mod_cast h) plus
lemma prod_lo (h : e*D ≤ a*c) : q e ≤ q a*q c := by
  simp only [q,div_mul_div_comm]
  rw [show (a:ℝ)*c/((D:ℝ)*D)=(a:ℝ)*c/D/D by ring,div_le_div_iff_of_pos_right plus,le_div_iff₀ plus]
  exact_mod_cast h
lemma prod_hi (h : a*c ≤ f*D) : q a*q c ≤ q f := by
  simp only [q,div_mul_div_comm]
  rw [show (a:ℝ)*c/((D:ℝ)*D)=(a:ℝ)*c/D/D by ring,div_le_div_iff_of_pos_right plus,div_le_iff₀ plus]
  exact_mod_cast h

namespace Box
lemma nat (n : ℕ) (h : decide (a ≤ (n:ℤ)*D ∧ (n:ℤ)*D ≤ b) = true) :
    Box (n:ℝ) a b := by
  obtain ⟨l,r⟩ := of_decide_eq_true h
  constructor
  · rw [q,div_le_iff₀ plus];exact_mod_cast l
  · rw [q,le_div_iff₀ plus];exact_mod_cast r

lemma trim (p : Box x a b) (h : decide (c ≤ a ∧ b ≤ d) = true) : Box x c d :=
  let h' := of_decide_eq_true h
  ⟨(ord h'.1).trans p.lo,p.hi.trans (ord h'.2)⟩
lemma pos (p : Box x a b) (h : decide (0 < a) = true) : 0 < x :=
  lt_of_lt_of_le (div_pos (by exact_mod_cast of_decide_eq_true h) plus) p.lo
lemma nn (p : Box x a b) (h : decide (0 ≤ a) = true) : 0 ≤ x :=
  (div_nonneg (by exact_mod_cast of_decide_eq_true h) plus.le).trans p.lo
lemma lt (p : Box x a b) (r : Box y c d) (h : decide (b < c) = true) : x < y :=
  lt_of_le_of_lt p.hi (lt_of_lt_of_le (strict (of_decide_eq_true h)) r.lo)
lemma le (p : Box x a b) (r : Box y c d) (h : decide (b ≤ c) = true) : x ≤ y :=
  p.hi.trans ((ord (of_decide_eq_true h)).trans r.lo)
lemma neg (p : Box x a b) : Box (-x) (-b) (-a) := by
  constructor <;> simp only [q,Int.cast_neg,neg_div,neg_le_neg_iff] <;> first | exact p.hi | exact p.lo
lemma sum (p : Box x a b) (r : Box y c d) : Box (x+y) (a+c) (b+d) := by
  constructor <;> simp only [q,Int.cast_add,add_div] <;> first | exact add_le_add p.lo r.lo | exact add_le_add p.hi r.hi
lemma sub (p : Box x a b) (r : Box y c d) : Box (x-y) (a-d) (b-c) := by
  constructor <;> simp only [q,Int.cast_sub,sub_div] <;> first | exact sub_le_sub p.lo r.hi | exact sub_le_sub p.hi r.lo
end Box

end PL01.Family.FineBounds
