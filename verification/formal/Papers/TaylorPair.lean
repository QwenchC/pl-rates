import Papers.CapSigns
open Set Real Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Relative.Threshold

variable {x y z f w t u e θ r d b h : ℝ} {κ κ' : Param}

lemma increasing {g g' : ℝ → ℝ} (h : x≤y)
    (hd : ∀ u∈Icc x y, HasDerivAt g (g' u) u)
    (hp : ∀ u∈Icc x y, 0≤g' u) : g x≤g y :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x y)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt)
    (fun u hu => hp u (interior_subset hu)) (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

def term (m : ℕ) (x : ℝ) := x^m / m.factorial
def ts : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => ts n x+(-1)^(n+1)*term (2*n+3) x
def tc : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, x => tc n x+(-1)^(n+1)*term (2*n+2) x

lemma term_der (n : ℕ) (x : ℝ) : HasDerivAt (term (n+1)) (term n x) x := by
  convert ((hasDerivAt_id' x).pow (n+1)).div_const (↑(n+1).factorial : ℝ) using 1 <;> try rfl
  simp only [term,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,
    mul_one]
  field_simp

lemma ts_der (n : ℕ) (x : ℝ) : HasDerivAt (ts n) (tc n x) x := by
  induction n with
  | zero => exact hasDerivAt_id' x
  | succ n ih => exact ih.add ((term_der (2*n+2) x).const_mul ((-1:ℝ)^(n+1)))

lemma tc_der (n : ℕ) (x : ℝ) : HasDerivAt (tc (n+1)) (-ts n x) x := by
  induction n with
  | zero =>
    convert (hasDerivAt_const x (1:ℝ)).add ((term_der 1 x).const_mul ((-1:ℝ)^1)) using 1 <;> try rfl
    simp [ts,term]
  | succ n ih =>
    convert ih.add ((term_der (2*n+3) x).const_mul ((-1:ℝ)^(n+2))) using 1 <;> try rfl
    rw [ts,pow_succ (-1:ℝ) (n+1)]
    ring

lemma ts_zero (n : ℕ) : ts n 0=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ts,term,ih]

lemma tc_zero (n : ℕ) : tc n 0=1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tc,term,ih]

end PL01.Family.Relative.Threshold
