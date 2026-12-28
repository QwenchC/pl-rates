import Papers.TrellisBox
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

lemma ord {k l : ℤ} (h : k ≤ l) : value k ≤ value l :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) up.le

lemma strict {k l : ℤ} (h : k < l) : value k < value l :=
  div_lt_div_of_pos_right (Int.cast_lt.mpr h) up

lemma exactValue (m : ℤ) : (lift m).Holds (value m) := ⟨le_rfl,le_rfl⟩
lemma natValue (n : ℕ) : (nat n).Holds (n:ℝ) := by
  have h : value (n*unit : ℕ)=(n:ℝ) := by
    rw [value,Int.cast_natCast,Nat.cast_mul,mul_div_cancel_right₀ _ up.ne']
  exact h ▸ exactValue (n*unit : ℕ)
lemma zero : (0:Cell).Holds 0 := by simpa using! natValue 0
lemma one : (1:Cell).Holds 1 := by simpa using! natValue 1
lemma two : (2:Cell).Holds 2 := by simpa using! natValue 2

namespace Holds
lemma pos (h : a.Holds x) (hp : a.pos=true) : 0 < x :=
  (div_pos (Int.cast_pos.mpr (of_decide_eq_true hp)) up).trans_le h.1
lemma nn (h : a.Holds x) (hp : a.nn=true) : 0 ≤ x :=
  (div_nonneg (Int.cast_nonneg (of_decide_eq_true hp)) up.le).trans h.1
lemma lt (h : a.Holds x) (k : b.Holds y) (hp : a.lt b=true) : x < y :=
  h.2.trans_lt ((strict (of_decide_eq_true hp)).trans_le k.1)
lemma le (h : a.Holds x) (k : b.Holds y) (hp : a.le b=true) : x ≤ y :=
  h.2.trans ((ord (of_decide_eq_true hp)).trans k.1)
lemma inside (h : a.Holds x) (hu : a.inside b=true) : b.Holds x := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hu
  exact ⟨(ord (of_decide_eq_true hl)).trans h.1,h.2.trans (ord (of_decide_eq_true hr))⟩
lemma add (h : a.Holds x) (k : b.Holds y) : (a+b).Holds (x+y) := by
  change value (a.lo+b.lo) ≤ _ ∧ _ ≤ value (a.hi+b.hi)
  simp only [value,Int.cast_add,add_div]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩
lemma neg (h : a.Holds x) : (-a).Holds (-x) := by
  change value (-a.hi) ≤ _ ∧ _ ≤ value (-a.lo)
  simp only [value,Int.cast_neg,neg_div,neg_le_neg_iff]
  exact ⟨h.2,h.1⟩
lemma sub (h : a.Holds x) (k : b.Holds y) : (a-b).Holds (x-y) := by
  change value (a.lo-b.hi) ≤ _ ∧ _ ≤ value (a.hi-b.lo)
  simp only [value,Int.cast_sub,sub_div]
  exact ⟨sub_le_sub h.1 k.2,sub_le_sub h.2 k.1⟩

lemma abs (h : a.Holds x) : |x| ≤ value a.mag := by
  refine abs_le.mpr ⟨?_,h.2.trans (ord (le_max_right _ _))⟩
  exact neg_le.mp (h.neg.2.trans (ord (le_max_left _ _)))
end Holds
end Cell

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
