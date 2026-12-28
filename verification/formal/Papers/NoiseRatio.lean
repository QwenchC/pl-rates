import Papers.NoiseDet
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise
variable {A D : Plan} {c d t u x y z w r s b h : ℝ} {i j v : ℚ}

variable {e : ℝ → ℝ}

lemma scale_limit (hn : ∀ᶠ p in 𝓝[>] (0:ℝ), 0≤e p)
    (ht : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 b)) :
    Tendsto (fun p : ℝ => p^(1/6:ℝ)*H (e p/p^(1/6:ℝ))) (𝓝[>] (0:ℝ)) (𝓝 (b*slope)) := by
  have hu := zero_power (show (0:ℝ)<1/6 by norm_num)
  have hb : 0≤b := ge_of_tendsto ht hn
  rcases hb.eq_or_lt with h|h
  · subst b
    rw [zero_mul]
    have h0 : Tendsto (fun p : ℝ => p^(1/6:ℝ)*C+e p*B) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa using (hu.mul_const C).add (ht.mul_const B)
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [self_mem_nhdsWithin,hn] with p hp he
      have h1 := mem_Ioi.mp hp
      have h2 : 0≤e p/p^(1/6:ℝ) := by positivity
      have h3 := mpos
      exact mul_nonneg (by positivity) ((by positivity : 0≤2*m*(e p/p^(1/6:ℝ))).trans (floor_gain h2))
    filter_upwards [self_mem_nhdsWithin,hn] with p hp he
    have h1 := mem_Ioi.mp hp
    have h2 : 0<p^(1/6:ℝ) := by positivity
    apply (mul_le_mul_of_nonneg_left (H_le (div_nonneg he h2.le)) h2.le).trans
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ h2.ne']
  have hin : Tendsto (fun p : ℝ => p^(1/6:ℝ)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hu,?_⟩
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact Real.rpow_pos_of_pos (mem_Ioi.mp hp) _
  have hh : Tendsto (fun p => e p/p^(1/6:ℝ)) (𝓝[>] (0:ℝ)) atTop := by
    simpa only [div_eq_mul_inv,Pi.inv_apply] using ht.pos_mul_atTop h hin.inv_tendsto_nhdsGT_zero
  apply (ht.mul (asymptotic_slope.comp hh)).congr'
  filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds h)] with p hp he
  have hp' := mem_Ioi.mp hp
  have he' : 0<e p := he
  simp only [Function.comp_apply]
  field_simp

end PL01.Family.Coin.Noise
