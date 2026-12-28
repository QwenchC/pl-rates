import Papers.ProfileSeries
open Real Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Profile
variable {p z v t c q x y r : ℝ} {Q Z : ℝ → ℝ}

/-- The Laurent calculation for Q is an explicit input, not inferred from
the reference equation. The latter is solved to sufficient order above. -/
def EndSeries (Q : ℝ → ℝ) :=
  (fun t => Q (1-t)-qterm t) =O[right] (fun t : ℝ => t^11)

theorem gain_series (hQ : EndSeries Q) :
    (fun t => gain Q (1-t)-benefit t) =O[right] (fun t : ℝ => t^7) := by
  have hc : Continuous (fun t => 1-benefit t) := by unfold benefit;fun_prop
  have hb := (hc.continuousAt (x:=0) |>.continuousWithinAt (s:=Ioi 0) |>.tendsto).isBigO_one ℝ
  have h : (fun t => zed t^4*(1-benefit t)-Q (1-t)) =O[right] (fun t : ℝ => t^11) := by
    have h1 := (power_series.mul hb).congr (fun _ => rfl) (fun _ => mul_one _)
    unfold EndSeries at hQ
    exact ((h1.add correction).sub hQ).congr (fun _ => by ring) (fun _ => rfl)
  obtain ⟨d,hd⟩ := isBigO_iff.mp h
  apply IsBigO.of_bound (|d|/c₀^4)
  filter_upwards [hd,small] with t he ht
  have h₁ := ht.1.1
  have h₂ := cp
  have hz := (fixed ht.1).2.1
  have hp := (mul_pos h₂ h₁).trans_le hz
  have ha := pow_le_pow_left₀ (mul_pos h₂ h₁).le hz 4
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤ t^11)] at he
  have hh : |zed t^4*(1-benefit t)-Q (1-t)|≤|d| *t^11 :=
    he.trans (mul_le_mul_of_nonneg_right (le_abs_self d) (by positivity))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤ t^7),
    show gain Q (1-t)-benefit t=(zed t^4*(1-benefit t)-Q (1-t))/zed t^4 by
      change 1-Q (1-t)/zed t^4-benefit t=_
      field_simp;ring,
    abs_div,abs_of_pos (pow_pos hp 4),div_le_iff₀ (by positivity)]
  refine hh.trans ?_
  calc
    _ = |d|/c₀^4*t^7*(c₀*t)^4 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)

theorem leading_gain (hQ : EndSeries Q) :
    (fun t => gain Q (1-t)-π^2/64*t^4) =O[right] (fun t : ℝ => t^6) := by
  have hs : (fun t : ℝ => t^7) =O[right] (fun t : ℝ => t^6) :=
    from_factor (g:=fun t => t) continuous_id (by intro t;ring)
  have ht := (isBigO_refl (fun t : ℝ => t^6) right).const_mul_left ((5-c₀^2)*c₀^4/4)
  exact (((gain_series hQ).trans hs).sub ht).congr
    (fun t => by simp only [benefit,c₀];ring) (fun _ => rfl)

end PL01.Family.TwoQuery.Profile
