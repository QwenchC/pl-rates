import Family.WBox
/-! Absolute perturbation radii and extension through the vertical axis. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h k α β t e r s u v w D C η z a b d : ℝ} {F G : Smooth E} {x y : E}
/-- Squared factor with an absolute displacement radius per unit gradient.
At h = 0 this still allows an arbitrary nonnegative radius. -/
def ballCost (p ℓ h w : ℝ) :=
  if h≤0 then (1-h+w)^2 else factorSq p ℓ h (w/h)

lemma ballCost_rel (H : Valid p ℓ) (he : 0≤e) (h : ℝ) :
    ballCost p ℓ h (|h| *e)=factorSq p ℓ h e := by
  rcases le_or_gt h 0 with hh|hh
  · rw [ballCost,ite_eq_left hh,negative H hh he,amp,abs_of_nonneg (by linarith : 0≤1-h)]
  rw [ballCost,ite_eq_right hh.not_ge,abs_of_pos hh,mul_div_cancel_left₀ _ hh.ne']

lemma ballCost_lower (H : Valid p ℓ) (hw : 0≤w) (h : ℝ) :
    (1-h+w)^2 ≤ ballCost p ℓ h w := by
  rw [ballCost]
  split_ifs with hh
  · exact le_rfl
  have ht := div_nonneg hw (le_of_not_ge hh)
  have hv : |1-w/h-1| ≤ w/h := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg ht]
  have hy := unique (sharp H ht h).1 (rescaled_hit H ht H.hp' le_rfl hv h)
  rwa [mul_one,mul_sub,mul_one,mul_div_cancel₀ _ (lt_of_not_ge hh).ne',sub_sub_eq_add_sub,
    add_sub_right_comm] at hy

lemma ballCost_mono (H : Valid p ℓ) (hu : 0≤u) (hv : u≤v) (h : ℝ) :
    ballCost p ℓ h u ≤ ballCost p ℓ h v := by
  rw [ballCost,ballCost]
  split_ifs with hh
  · exact pow_le_pow_left₀ (by linarith only [hh,hu]) (by linarith only [hv]) 2
  have hx := (lt_of_not_ge hh).le
  have ht := div_nonneg hu hx
  have hz := div_nonneg (hu.trans hv) hx
  apply unique _ (sharp (E:=Plane) H ht h).2
  intro G hg hl hn x y hy
  exact (sharp H hz h).1 G hg hl hn x y (hy.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv hx) (abs_nonneg h)) (norm_nonneg _)))

/-- The value on the vertical axis is the limit of contacts on a cost level set. -/
lemma Floor.vertical (J : Floor p ℓ h w r C η) (H : Valid p ℓ) (hu : 0≤u) :
    minor p r C η (0-h) (u-w) ≤ (1+u)^2 := by
  let q (k : ℝ) := minor p r C η (k-h) (k+u-w)
  have hc : Continuous q := by unfold q minor;fun_prop
  have hl : q 0 ≤ (1+u)^2 := by
    apply le_of_tendsto (hc.continuousWithinAt (s:=Ioi 0) (x:=0))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with k hk
    have ht : 1≤(k+u)/k := (le_div_iff₀ hk.1).mpr (by linarith only [hu])
    have hv := J.lower k _ hk.1.le (zero_le_one.trans ht)
    rw [uncontrolled H ht,amp,abs_of_pos hk.1,abs_of_nonneg (sub_nonneg.mpr hk.2.le),
      mul_div_cancel₀ _ hk.1.ne',show 1-k+(k+u)=1+u by ring] at hv
    exact hv
  simpa [q] using hl

end Relative
end PL01.Family
