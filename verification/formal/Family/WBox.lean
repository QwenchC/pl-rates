import Family.WWitness
/-! Evaluation conventions, arbitrary powers and a finite-precision choice of step. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
variable {κ : Param}

lemma angle_evaluation (κ : Param) (hz : 0≤z) (hv : z<v) :
    angle κ z v=arctan z+κ.K*arctan (κ.K*(v-z)/(κ.b+v*z)) := by
  have hk := κ.Kpos
  have hv0 := hz.trans_lt hv
  have ht : v/κ.K*(-(z/κ.K))<1 :=
    lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (neg_nonpos.mpr (by positivity))) zero_lt_one
  rw [angle,sub_eq_add_neg,← arctan_neg,arctan_add ht]
  have hu := mul_nonneg hv0.le hz
  rw [← κ.Ksq]
  have hi : 0<κ.K^2+v*z := add_pos_of_pos_of_nonneg (sq_pos_of_pos hk) hu
  congr 3
  rw [div_eq_div_iff (sub_pos.mpr ht).ne' hi.ne']
  field_simp
  ring

lemma ratio_evaluation (κ : Param) (z v : ℝ) :
    ratio κ z v=√((κ.b+z^2)/(κ.b+v^2)) := by
  rw [← ratio_sq κ,sqrt_sq (ratio_pos κ z v).le]

lemma energy_evaluation (H : Interior p ℓ) (z : ℝ) :
    energyAt (param H) z=(1+z^2)/(1/p+z^2) := by
  change (p/(1-p)*(1+z^2))/(1+p/(1-p)*(1+z^2))=_
  have hp := H.hp
  have hs := sub_pos.mpr H.hp'
  field_simp
  ring

theorem Contact.rate_interval (J : Contact p ℓ h t r C η) (H : Valid p ℓ)
    (he : 0≤e) (k : ℝ) (N : ℕ) :
    let d := travel k e h t
    ((max 0 (r-d))^2)^N ≤ (factorSq p ℓ k e)^N ∧ (factorSq p ℓ k e)^N ≤ ((r+d)^2)^N := by
  intro d
  have hx : |amplitude p ℓ k e-r|≤d := J.transfer H he _
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  rw [← sq_amplitude H he k]
  have hh := amplitude_nn p ℓ k e
  exact ⟨pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (le_max_left _ _)
    (max_le hh (by linarith only [h1])) 2) N,
    pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hh (by linarith only [h2]) 2) N⟩

/-- Cost after replacing the exact step by a concrete decimal step. -/
theorem rounded (H : Valid p ℓ) (he : 0≤e) (hu : factorSq p ℓ h e ≤ u)
    (hd : |k-h|≤d) (N : ℕ) :
    factorSq p ℓ k e ^ N ≤ ((√u+(1+e)*d)^2)^N := by
  have ht : travel k e h e ≤ (1+e)*d := by
    have hy : |(|k|-|h|)|≤|k-h| := by
      simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le k h
    rw [travel,← sub_mul,abs_mul,abs_of_nonneg he]
    linarith only [hd,mul_le_mul_of_nonneg_right (hy.trans hd) he]
  rw [← sq_amplitude H he k]
  apply pow_le_pow_left₀ (sq_nonneg _)
  exact pow_le_pow_left₀ (amplitude_nn ..) ((amplitude_transfer H he he).trans
    (add_le_add (sqrt_le_sqrt hu) ht)) 2

end Relative
end PL01.Family
