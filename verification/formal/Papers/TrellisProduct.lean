import Papers.TrellisHolds
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle.Directed
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open scoped RealInnerProductSpace
variable {x y z : ℝ} {i j k l n : ℕ}
namespace Cell
variable {a b c : Cell}

lemma dp : 0 < (unit:ℤ) := by norm_num [unit]
lemma floor_le (k : ℤ) : k/unit*(unit:ℤ) ≤ k := Int.ediv_mul_le k dp.ne'
lemma ceil_ge {k d : ℤ} (h : 0 < d) : k ≤ -(-k/d)*d := by
  rw [neg_mul,le_neg]
  exact Int.ediv_mul_le _ h.ne'

lemma lowProd {k l j : ℤ} (h : j ≤ k*l) : value (j/unit) ≤ value k*value l := by
  rw [value,value,value,div_mul_div_comm,
    show (k:ℝ)*l/((unit:ℝ)*unit)=(k:ℝ)*l/unit/unit by ring,
    div_le_div_iff_of_pos_right up,le_div_iff₀ up]
  exact_mod_cast (floor_le j).trans h

lemma highProd {k l j : ℤ} (h : k*l ≤ j) : value k*value l ≤ value (-(-j/unit)) := by
  rw [value,value,value,div_mul_div_comm,
    show (k:ℝ)*l/((unit:ℝ)*unit)=(k:ℝ)*l/unit/unit by ring,
    div_le_div_iff_of_pos_right up,div_le_iff₀ up]
  exact_mod_cast h.trans (ceil_ge dp)

lemma corners (p : a.Holds x) (r : b.Holds y)
    (h₀ : z ≤ value a.lo*value b.lo) (h₁ : z ≤ value a.lo*value b.hi)
    (h₂ : z ≤ value a.hi*value b.lo) (h₃ : z ≤ value a.hi*value b.hi) : z ≤ x*y := by
  have choose (w : ℝ) (u : z ≤ w*value b.lo) (v : z ≤ w*value b.hi) : z ≤ w*y := by
    rcases le_total 0 w with h|h
    · exact u.trans (mul_le_mul_of_nonneg_left r.1 h)
    · exact v.trans (mul_le_mul_of_nonpos_left r.2 h)
  rcases le_total 0 y with h|h
  · exact (choose _ h₀ h₁).trans (mul_le_mul_of_nonneg_right p.1 h)
  · exact (choose _ h₂ h₃).trans (mul_le_mul_of_nonpos_right p.2 h)

lemma Holds.mul (p : a.Holds x) (r : b.Holds y) : (a*b).Holds (x*y) := by
  let L := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let U := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  change value (L/unit) ≤ _ ∧ _ ≤ value (-(-U/unit))
  constructor
  · apply corners p r <;> apply lowProd <;> unfold L <;> simp [min_le_iff]
  rw [←neg_le_neg_iff,←neg_mul]
  have aux {k l : ℤ} (h : k*l ≤ U) : -value (-(-U/unit)) ≤ value (-k)*value l := by
    rw [show value (-k)= -value k by simp [value,neg_div],neg_mul,neg_le_neg_iff]
    exact highProd h
  apply corners p.neg r
  · exact aux ((le_max_left (a.hi*b.lo) (a.hi*b.hi)).trans (le_max_right _ _))
  · exact aux ((le_max_right (a.hi*b.lo) (a.hi*b.hi)).trans (le_max_right _ _))
  · exact aux ((le_max_left (a.lo*b.lo) (a.lo*b.hi)).trans (le_max_left _ _))
  · exact aux ((le_max_right (a.lo*b.lo) (a.lo*b.hi)).trans (le_max_left _ _))

lemma Holds.sq (p : a.Holds x) : a.sq.Holds (x^2) := by rw [pow_two]; exact p.mul p
end Cell

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
