import Papers.FixedWeights
open Real Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]
variable {D : Type v} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D]

namespace Coin.Fixed
open Oracle
variable {F : Smooth E} {a b c β u δ τ ε t r q e α L : ℝ}
variable {X P V R W U C Y Z A B D₀ x y z : E} {n i j k l : ℕ}

lemma factor_bounds (ha : Mode α) (hn : 0<n) : factor n α ∈ Icc (2:ℝ) 4 := by
  have hd := base_pos hn
  have hu : 0 ≤ 1-α ∧ 1-α ≤ 1 := by rcases ha with h|h <;> rw [h] <;> norm_num
  have hc : (1-α)/tailSum n 0 ≤ 2 :=
    (div_le_iff₀ hd).mpr (by linarith only [hu.2,(room hn).1])
  rw [factor]
  exact ⟨le_add_of_nonneg_right (div_nonneg hu.1 hd.le),by linarith only [hc]⟩

lemma initial (ha : Mode α) (hn : 0<n) : α+factor n α*node n 1 ∈ Icc (0:ℝ) 3 := by
  have he := split_rate hn α
  rw [rate_zero hn] at he
  have hs : 0 ≤ shiftRate n α 1 := by
    rcases eq_or_lt_of_le (show 1 ≤ n from hn) with h|h
    · simp [shiftRate,tailSum,←h]
    exact (less ha le_rfl h).1
  have ha' : 0 ≤ α := by rcases ha with h|h <;> simp [h]
  have hb := factor_bounds ha hn
  exact ⟨add_nonneg ha' (mul_nonneg (by linarith only [hb.1]) (node_bounds n 1).1),
    by linarith only [he,hs,(node_bounds n 1).2]⟩

lemma mult_rule (ha : Mode α) (hi : 1 ≤ i) (ht : i<n) :
    mult n α i*shiftRate n α i=mult n α i-1 ∧
    mult n α i ∈ Icc (1:ℝ) (1+(n:ℝ)-i) := by
  obtain ⟨h,r⟩ := less ha hi ht
  have hp := sub_pos.mpr r
  rw [mult,inv_eq_one_div]
  refine ⟨by field_simp;ring,(le_div_iff₀ hp).mpr (by linarith),(div_le_iff₀ hp).mpr ?_⟩
  have hd : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hn : (i:ℝ) ≤ (n:ℝ) := by exact_mod_cast ht.le
  have hb := base_pos (lt_of_le_of_lt (by omega) ht)
  rcases ha with ha|ha
  · rw [ha,shiftRate,sub_zero,one_mul,one_sub_div hb.ne',←mul_div_assoc,le_div_iff₀ hb]
    have hu : tailSum n 0-tailSum n i=i := by
      rw [tailSum,ite_eq_right (by omega : 0≠n),tailSum,ite_eq_right ht.ne,Nat.cast_zero]
      ring
    rw [hu]
    linarith only [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hd),(room ht).2,hu]
  rw [ha,shiftRate,sub_self,zero_mul,zero_div,sub_zero,mul_one]
  linarith

end Coin.Fixed
end PL01.Family
