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

lemma inverted {k : ℤ} (h : 0 < k) :
    value ((unit:ℤ)^2/k) ≤ (value k)⁻¹ ∧ (value k)⁻¹ ≤ value (-(-((unit:ℤ)^2)/k)) := by
  have hk := (Int.cast_pos.mpr h : (0:ℝ)<k)
  unfold value
  rw [inv_div,div_le_div_iff₀ up hk,div_le_div_iff₀ hk up,←pow_two]
  constructor
  · simpa only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] using
      (Int.cast_le (R:=ℝ)).mpr (Int.ediv_mul_le ((unit:ℤ)^(2:ℕ)) h.ne')
  · simpa only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] using
      (Int.cast_le (R:=ℝ)).mpr (ceil_ge (k:=(unit:ℤ)^(2:ℕ)) h)

lemma Holds.inv (p : a.Holds x) (h : a.pos=true) : a.inv.Holds x⁻¹ := by
  have hl : 0 < a.lo := of_decide_eq_true h
  have hp : 0 < value a.lo := div_pos (Int.cast_pos.mpr hl) up
  have hw : 0 < a.hi := by
    by_contra! hn
    have hh := (hp.trans_le p.1).trans_le p.2
    exact hh.not_ge (div_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hn) up.le)
  exact ⟨(inverted hw).1.trans (by
    simpa only [one_div] using one_div_le_one_div_of_le (p.pos h) p.2),(by
      rw [←one_div]
      exact (one_div_le_one_div_of_le hp p.1).trans (by rw [one_div];exact (inverted hl).2))⟩

lemma Holds.div (p : a.Holds x) (r : b.Holds y) (h : b.pos=true) : (a/b).Holds (x/y) := by
  rw [div_eq_mul_inv]
  exact p.mul (r.inv h)
end Cell

end PL01.Family.Coin.Fixed.Core.Saddle.Directed
