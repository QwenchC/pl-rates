import Papers.SignJump
/-! Sum jumps by a locally constant correction to the right limit. -/
open Polynomial Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.RealSigns
variable {p q r : ℝ[X]} {a b t x y z : ℝ} {L : Filter ℝ}

lemma spread {f : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (h : ∀ᶠ t in 𝓝[S] x, f t=a) : ∀ᶠ t in 𝓝[S] x, ∀ᶠ u in 𝓝 t, f u=a := by
  have he := (eventually_nhdsWithin_iff.mp h).eventually_nhds
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with t ht hu
  exact hu.mp (by filter_upwards [hS.mem_nhds ht] with u h1 h2 using h2 h1)

def offset (p : ℝ[X]) (S : Finset ℝ) (x : ℝ) :=
  edge p (𝓝[>] x)-∑ z ∈ S, if z ≤ x then swing p z else 0

lemma fixed (p : ℝ[X]) (S : Finset ℝ) (h : ∀ x, x ∉ S → swing p x=0) :
    IsLocallyConstant (offset p S) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ha : ∀ᶠ t in 𝓝 x, ∀ z ∈ S, z≠x → (z≤t ↔ z≤x) := by
    apply (eventually_all_finset _).mpr
    intro z _
    by_cases he : z=x
    · exact Eventually.of_forall fun _ hc => (hc he).elim
    rcases lt_or_gt_of_ne he with e|e
    · filter_upwards [lt_mem_nhds e] with t ht _ using iff_of_true (le_of_lt ht) e.le
    filter_upwards [gt_mem_nhds e] with t ht _ using iff_of_false (not_le.mpr ht) e.not_ge
  rw [← nhdsNE_sup_pure x,← nhdsLT_sup_nhdsGT,eventually_sup,eventually_sup]
  refine ⟨⟨?_,?_⟩,by simp⟩
  · filter_upwards [spread isOpen_Iio (before p x),ha.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hu hs
    have he : edge p (𝓝[>] t)=edge p (𝓝[<] x) := edge_eq (ht.filter_mono nhdsWithin_le_nhds)
    have hf : (∑ z ∈ S, if z≤x then swing p z else 0) =
        (∑ z ∈ S, if z≤t then swing p z else 0)+swing p x := by
      have hg : (∑ z ∈ S, if z=x then swing p x else 0)=swing p x := by
        by_cases hk : x∈S
        · simp [hk]
        simp [h _ hk]
      conv_rhs => rhs;rw [← hg]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z hz => ?_
      by_cases hx : z=x
      · subst z;simp [(show t<x from hs).not_ge]
      simp [hx,hu z hz hx]
    rw [offset,offset,he,hf,swing]
    ring
  filter_upwards [spread isOpen_Ioi (after p x),ha.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hu hs
  have he : edge p (𝓝[>] t)=edge p (𝓝[>] x) := edge_eq (ht.filter_mono nhdsWithin_le_nhds)
  rw [offset,offset,he]
  congr 1
  refine Finset.sum_congr rfl fun z hz => ?_
  by_cases hx : z=x
  · subst z;simp [(show x<t from hs).le]
  simp [hu z hz hx]

end PL01.Family.RealSigns
