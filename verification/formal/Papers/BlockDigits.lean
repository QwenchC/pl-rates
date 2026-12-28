import Papers.BlockMask
namespace PL01.Family.BoxProof

variable {k n i x y m a b c : ℕ}

lemma digit_add (hx : digit k x i<2^k) (hy : digit k y i<2^k) :
    digit k x i ≤ digit k (x+y) i := by
  let B := base k
  let Z := B^i
  let c := if Z≤x%Z+y%Z then 1 else 0
  have hc : c≤1 := by unfold c;split <;> omega
  have he : (x+y)/Z=x/Z+y/Z+c := Nat.add_div (pow_pos (base_pos k) i)
  have hh : digit k x i+digit k y i+c<B := by unfold B;rw [base_eq];omega
  have hv : digit k (x+y) i=(x/Z+y/Z+c)%B := by unfold digit;rw [he]
  rw [hv,Nat.add_mod,Nat.add_mod (x/Z),Nat.mod_eq_of_lt (a:=c)
    (by unfold B; exact hc.trans_lt (base_big k))]
  rw [Nat.mod_eq_of_lt (show x/Z%B+y/Z%B<B by
    change digit k x i+digit k y i<B;omega)]
  change digit k x i ≤ (digit k x i+digit k y i+c)%B
  rw [Nat.mod_eq_of_lt hh]
  exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

lemma digit_order (h : i<n) (hxy : x≤y)
    (hu : (y-x) &&& mask k n=0) (hx : digit k x i<2^k) :
    digit k x i≤digit k y i := by
  simpa only [Nat.add_sub_of_le hxy] using digit_add hx (checked_bit h hu)

abbrev Idx := ℕ × ℕ × ℕ
abbrev Point := ℝ × ℝ × ℝ
structure Radix where
  k : ℕ
  u : ℕ
  v : ℕ

def slot (g : Radix) (a : Idx) := a.1+g.u*(a.2.1+g.v*a.2.2)
def place (g : Radix) (a : Idx) := base g.k ^ slot g a
def mon (p : Point) (a : Idx) := p.1^a.1 * p.2.1^a.2.1 * p.2.2^a.2.2

variable {g : Radix} {e f d : Idx}
lemma slot_mono (h : e≤d) : slot g e ≤ slot g d :=
  Nat.add_le_add h.1 (Nat.mul_le_mul_left _ (Nat.add_le_add h.2.1 (Nat.mul_le_mul_left _ h.2.2)))

lemma unpair {i j s t r : ℕ} (hi : i<r) (hj : j<r) (h : i+r*s=j+r*t) :
    i=j ∧ s=t := by
  have h1 := congrArg (· % r) h
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at h1
  rw [h1] at h
  exact ⟨h1,Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hi) (Nat.add_left_cancel h)⟩

lemma separate (hu : d.1<g.u) (hv : d.2.1<g.v) (he : e≤d) (hf : f≤d)
    (h : slot g e=slot g f) : e=f := by
  obtain ⟨h1,h2⟩ := unpair (he.1.trans_lt hu) (hf.1.trans_lt hu) h
  obtain ⟨h3,h4⟩ := unpair (he.2.1.trans_lt hv) (hf.2.1.trans_lt hv) h2
  exact Prod.ext h1 (Prod.ext h3 h4)

end PL01.Family.BoxProof
