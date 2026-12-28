import Papers.ModeSigns
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.PG.Action
variable {p ℓ β L c m k α ρ z y t x a b C h M K D J ξ ε σ : ℝ}
variable {l u f g : ℝ → ℝ}

namespace Modes
variable {P : Modes} {A : Ledger}

open intervalIntegral

theorem primitive {x : ℝ} (hab : a<b) (hf : ContinuousOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, g a=x ∧ ∀ y∈Icc a b, HasDerivAt g (f y) y := by
  let r := fun t => max a (min t b)
  have he : Continuous r := by unfold r;fun_prop
  have hr : ∀ t,r t∈Icc a b := fun t =>
    ⟨le_max_left _ _,max_le hab.le (min_le_right _ _)⟩
  have h := hf.comp_continuous he hr
  refine ⟨fun t => x+∫ y in a..t,(f ∘ r) y,by simp,?_⟩
  intro y hy
  have e : (f ∘ r) y=f y := by
    simp only [Function.comp_apply,r,min_eq_left hy.2,max_eq_right hy.1]
  rw [← e]
  exact (integral_hasDerivAt_right (h.intervalIntegrable _ _)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt).const_add x

lemma from_right (hab : a<b) (h : Tendsto f (𝓝[>] a) (𝓝 x))
    (hd : ∀ t∈Ioc a b, ∃ d,HasDerivAt f d t ∧ 0≤d) : x≤f b := by
  have hi : ∀ᶠ y in 𝓝[>] a, f y≤f b := by
    filter_upwards [Ioo_mem_nhdsGT hab] with y hy
    have hy' : Icc y b ⊆ Ioc a b := fun t ht => ⟨hy.1.trans_le ht.1,ht.2⟩
    have e := monotoneOn_of_deriv_nonneg (convex_Icc y b)
      (f:=f) (fun t ht => (hd t (hy' ht)).choose_spec.1.continuousAt.continuousWithinAt)
      (fun t ht => (hd t (hy' (interior_subset ht))).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        obtain ⟨d,h1,h2⟩ := hd t (hy' (interior_subset ht))
        rw [h1.deriv];exact h2)
    exact e (left_mem_Icc.mpr hy.2.le) (right_mem_Icc.mpr hy.2.le) hy.2.le
  exact le_of_tendsto h hi

lemma same (hab : a<b) (h : Tendsto f (𝓝[>] a) (𝓝 x))
    (hd : ∀ t∈Ioc a b, HasDerivAt f 0 t) : f b=x := by
  have h1 := from_right hab h (fun t ht => ⟨0,hd t ht,le_rfl⟩)
  have h2 := from_right hab h.neg (fun t ht => ⟨-0,(hd t ht).neg,by simp⟩)
  exact le_antisymm (neg_le_neg_iff.mp h2) h1
end Modes
end PL01.Family.PG.Action
