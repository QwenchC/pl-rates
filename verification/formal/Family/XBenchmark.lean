import Family.XBoundary
/-! Exact quadratic benchmark and necessary and sufficient strict gap. -/
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology
noncomputable section
namespace PL01.Family
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E]

namespace Relative
variable {p ℓ h α β t e r s u : ℝ} {F G : Smooth E} {x y : E}

lemma negative (H : Valid p ℓ) (hh : h≤0) (he : 0≤e) :
    factorSq p ℓ h e=(amp h e)^2 := by
  have h1 : 1 ≤ amp h e := by
    unfold amp
    linarith only [hh,le_abs_self (1-h),mul_nonneg (abs_nonneg h) he]
  exact le_antisymm (unique (radial_bound (.inl h1)) (sharp (E:=Plane) H he h).2)
    (unique (sharp H he h).1 (radial_hit H he h))

lemma uncontrolled (H : Valid p ℓ) (he : 1≤e) (h : ℝ) :
    factorSq p ℓ h e=(amp h e)^2 := by
  have he' := zero_le_one.trans he
  have h1 : 1 ≤ amp h e := le_of_not_gt fun ht => he.not_gt ((stable_iff he').mp ht).2.2
  exact le_antisymm (unique (radial_bound (.inl h1)) (sharp (E:=Plane) H he' h).2)
    (unique (sharp H he' h).1 (radial_hit H he' h))

lemma small_eq (H : Valid p ℓ) (hh : 0≤h) (hs : h≤1) (he : 0≤e) (he' : e≤1) :
    factorSq p ℓ h e=(left p h e)^2 := by
  rcases he.eq_or_lt with hz|hz
  · rw [← hz,factorSq,ite_eq_left rfl,short H hh hs,left,sub_zero,mul_one]
  rcases he'.eq_or_lt with h1|h1
  · rw [uncontrolled H h1.ge,h1,amp,left,abs_of_nonneg hh,abs_of_nonneg (sub_nonneg.mpr hs)]
    ring
  rcases hh.eq_or_lt with hx|hx
  · rw [← hx,negative H le_rfl he];simp [amp,left]
  have hu := small (E:=Plane) H hx hs hz h1
  exact le_antisymm (unique hu.1 (sharp (E:=Plane) H he h).2) (unique (sharp H he h).1 hu.2)

lemma strong_eq (H : Valid p ℓ) (hi : ¬ Interior p ℓ) (hh : 1<h) (he : 0≤e) :
    factorSq p ℓ h e=(bench p h e)^2 := by
  obtain ⟨a,C,hb⟩ := effective H hh he
  have hz : ¬ Interior (tilt a p) (tilt a ℓ) := by
    intro ht
    rcases H.hp'.eq_or_lt with h1|h1
    · have heq : tilt a p=1 := by
        rw [h1,tilt,mul_one,mul_one,div_self C.gap.ne']
      exact ht.hp'.ne heq
    rcases H.hl'.eq_or_lt with h2|h2
    · exact ht.hl'.ne (congrArg (tilt a) h2)
    exact hi ⟨H.hp,h1,H.hl,h2⟩
  apply C.exact_bench H hh he hb
  rw [price,rate,ite_eq_right (zero_lt_one.trans (C.hgt hh)).not_ge,dite_eq_right hz]

theorem strict_iff (H : Interior p ℓ) (hh : 0≤h) (he : 0≤e) (he' : e≤1) :
    (bench p h e)^2<factorSq p ℓ h e ↔ 1<h ∧ test (param H) h e<1 := by
  refine ⟨?_,fun hg => boundary_low H hg.1 he hg.2⟩
  intro hx
  have ht : 1<h := by
    by_contra! hu
    rw [small_eq H.valid hh hu he he'] at hx
    have hz : 0 ≤ left p h e := by
      have h0 := mul_nonneg hh (sub_nonneg.mpr he')
      unfold left
      linarith only [hu,mul_le_of_le_one_right h0 H.hp'.le,mul_nonneg hh he]
    exact hx.not_ge (pow_le_pow_left₀ hz (le_max_left _ _) 2)
  exact ⟨ht,lt_of_not_ge fun hu => hx.ne (boundary_high H ht he hu).symm⟩
end Relative
end PL01.Family
