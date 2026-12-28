import Family.XBenchmark
/-! One-dimensional and strongly convex rates for relative errors. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

lemma bench_left (H : Valid p ℓ) (hh : 0≤h) (hs : h≤1) (_he : 0≤e) (he' : e≤1) :
    bench p h e=left p h e := by
  have h0 := mul_nonneg hh (sub_nonneg.mpr he')
  apply max_eq_left
  unfold right left
  linarith only [hs,mul_le_of_le_one_right h0 H.hp']

lemma strong_all (H : Valid p ℓ) (hi : ¬ Interior p ℓ) (hh : 0≤h) (he : 0≤e) (he' : e≤1) :
    factorSq p ℓ h e=(bench p h e)^2 := by
  rcases le_or_gt h 1 with hs|hs
  · rw [bench_left H hh hs he he',small_eq H hh hs he he']
  exact strong_eq H hi hs he

lemma line_read {x y : ℝ} (he : 0≤e) (hy : |y-x| ≤ e*|x|) :
    ∃ t, |t-1|≤e ∧ y=t*x := by
  by_cases hx : x=0
  · simp [hx] at hy
    exact ⟨1,by simpa using he,by simp [hx,hy]⟩
  refine ⟨y/x,?_,(div_mul_cancel₀ y hx).symm⟩
  rw [div_sub_one hx,abs_div,div_le_iff₀ (abs_pos.mpr hx)]
  exact hy

theorem line_bound (H : Valid p ℓ) (hh : 0<h) (he : 0≤e) (he' : e<1) :
    Bound ℝ p ℓ h e ((bench p h e)^2) := by
  intro F hp _ hn x y hy
  obtain ⟨v,hv,hy⟩ := (step_iff _ he).mp hy
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at hv
  obtain ⟨t,ht,rfl⟩ := line_read he hv
  have h0 : 0 < t := by linarith only [he',(abs_le.mp ht).1]
  have hx : y=step F (h*t) x := by
    rw [step,hy,smul_eq_mul,smul_eq_mul,mul_assoc]
  rw [hx]
  apply (line_step H.hp hp hn (mul_pos hh h0) x).trans
  apply mul_le_mul_of_nonneg_right _ (hn x)
  have h1 : 0 ≤ max (1-p*(h*t)) (h*t-1) := by
    rcases le_or_gt 1 (h*t) with hs|hs
    · exact (sub_nonneg.mpr hs).trans (le_max_right _ _)
    exact (sub_nonneg.mpr ((mul_le_of_le_one_left (mul_pos hh h0).le H.hp').trans hs.le)).trans
      (le_max_left _ _)
  apply pow_le_pow_left₀ h1 _ 2
  apply max_le_max
  · unfold left
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp ht).1 (mul_pos H.hp hh).le]
  unfold right
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hh.le]
end Relative
end PL01.Family
