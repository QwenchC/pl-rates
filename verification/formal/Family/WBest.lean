import Family.WJoint
/-! Global minimization, quadratic growth and strict optimality for every positive budget. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
theorem amplitude_continuous (H : Valid p ℓ) (he : 0≤e) :
    Continuous (fun h => amplitude p ℓ h e) := by
  have hu : 0 ≤ 1+e := by positivity
  suffices LipschitzWith ⟨1+e,hu⟩ (fun h => amplitude p ℓ h e) from this.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro h k
  simp only [Real.dist_eq]
  have ha : |(|h|-|k|)| ≤ |h-k| := by
    simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le h k
  apply (amplitude_lip H he he).trans
  change travel h e k e ≤ (1+e)*|h-k|
  rw [travel,← sub_mul,abs_mul,abs_of_nonneg he]
  linarith only [mul_le_mul_of_nonneg_right ha he]

theorem factor_continuous (H : Valid p ℓ) (he : 0≤e) :
    Continuous (fun h => factorSq p ℓ h e) := by
  convert (amplitude_continuous H he).pow 2 using 1
  funext h
  exact (sq_amplitude H he h).symm

def Best (p ℓ e h : ℝ) := 0<h ∧ ∀ k, factorSq p ℓ h e ≤ factorSq p ℓ k e

lemma best_exists (H : Valid p ℓ) (he : 0≤e) (he' : e<1) : ∃ h, Best p ℓ e h := by
  obtain ⟨h,_,hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 2)) (factor_continuous H he).continuousOn
  have h1 : factorSq p ℓ h e < 1 :=
    lt_of_le_of_lt (hm (show (1:ℝ)∈Icc 0 2 by norm_num)) ((contracts H he).mpr
      ⟨zero_lt_one,by linarith only [he'],he'⟩)
  refine ⟨h,((contracts H he).mp h1).1,?_⟩
  intro k
  rcases lt_or_ge (factorSq p ℓ k e) 1 with ht|ht
  · obtain ⟨hu,hv,_⟩ := (contracts H he).mp ht
    exact hm ⟨hu.le,by linarith only [hv,mul_nonneg hu.le he]⟩
  exact h1.le.trans ht

lemma Best.growth (B : Best p ℓ e h) (H : Valid p ℓ) (he : 0≤e) (hk : 0≤k) :
    factorSq p ℓ h e+p^2*(1-e)^2*(h-k)^2 ≤ factorSq p ℓ k e := by
  let q := fun t : ℝ => factorSq p ℓ h e+p^2*t*(1-e)^2*(h-k)^2
  suffices q 1 ≤ factorSq p ℓ k e by simpa only [q,mul_one] using this
  have hc : Continuous q := by unfold q;fun_prop
  apply le_of_tendsto (hc.continuousWithinAt (s:=Iio 1) (x:=1))
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with t ht
  have hv := fixed_error H B.1.le hk he ht.1.le (sub_nonneg.mpr ht.2.le)
    (show t+(1-t)=1 by ring)
  have hh := B.2 (t*h+(1-t)*k)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht.2)
  unfold q
  linarith only [hv,hh]

lemma Best.strict (B : Best p ℓ e h) (H : Valid p ℓ) (he : 0≤e) (he' : e<1)
    (hneq : h≠k) : factorSq p ℓ h e<factorSq p ℓ k e := by
  rcases le_or_gt 0 k with hk|hk
  · apply lt_of_lt_of_le _ (B.growth H he hk)
    exact lt_add_of_pos_right _ (mul_pos (mul_pos (sq_pos_of_pos H.hp)
      (sq_pos_of_pos (sub_pos.mpr he'))) (sq_pos_of_ne_zero (sub_ne_zero.mpr hneq)))
  refine lt_of_lt_of_le ((B.2 1).trans_lt ((contracts H he).mpr
    ⟨zero_lt_one,by linarith only [he'],he'⟩)) ?_
  exact le_of_not_gt fun hx => hk.not_ge ((contracts H he).mp hx).1.le

theorem unique_best (H : Valid p ℓ) (he : 0≤e) (he' : e<1) :
    ∃! h, Best p ℓ e h := by
  obtain ⟨h,B⟩ := best_exists H he he'
  exact ⟨h,B,fun k J => Classical.byContradiction fun hk => (J.2 h).not_gt (B.strict H he he' (Ne.symm hk))⟩

theorem Best.every_budget (B : Best p ℓ e h) (H : Valid p ℓ) (he : 0≤e) (he' : e<1)
    (hneq : h≠k) {N : ℕ} (hN : N≠0) :
    (factorSq p ℓ h e)^N < (factorSq p ℓ k e)^N :=
  pow_lt_pow_left₀ (B.strict H he he' hneq) (factor_nonneg H he _) hN

end Relative
end PL01.Family
