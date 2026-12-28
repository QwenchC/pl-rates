import Papers.TrellisProduct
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

lemma sqrt_nat (n : ℕ) :
    value (Nat.sqrt (n*unit))^2 ≤ value n ∧ value n ≤ value ((Nat.sqrt (n*unit):ℤ)+1)^2 := by
  unfold value
  rw [div_pow,div_pow,show (unit:ℝ)^2=(unit:ℝ)*unit by ring,
    ←div_div,←div_div,div_le_div_iff_of_pos_right up,div_le_div_iff_of_pos_right up,
    div_le_iff₀ up,le_div_iff₀ up]
  constructor
  · rw [pow_two]
    exact_mod_cast Nat.sqrt_le (n*unit)
  · exact_mod_cast (Nat.lt_succ_sqrt' (n*unit)).le

lemma Holds.root (p : a.Holds x) : a.root.Holds (√x) := by
  constructor
  · change value (Nat.sqrt (a.lo.toNat*unit)) ≤ √x
    rcases le_total 0 a.lo with h|h
    · have hn : 0 ≤ value a.lo := div_nonneg (Int.cast_nonneg h) up.le
      apply (Real.le_sqrt (by unfold value; positivity) (hn.trans p.1)).mpr
      exact (sqrt_nat a.lo.toNat).1.trans (by rw [Int.toNat_of_nonneg h]; exact p.1)
    rw [Int.toNat_of_nonpos h,zero_mul,Nat.sqrt_zero]
    simp [value]
  · change √x ≤ value ((Nat.sqrt (a.hi.toNat*unit):ℤ)+1)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by unfold value;positivity,p.2.trans ?_⟩
    exact (ord (Int.self_le_toNat _)).trans (sqrt_nat a.hi.toNat).2
end Cell

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
