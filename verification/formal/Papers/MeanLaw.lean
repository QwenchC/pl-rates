import Papers.MeanLimit
open Real Set Filter
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.Mean
variable {c u x y i₀ t v w d h z b L J ε ν α K : ℝ} {i j k : ℚ}

open MeasureTheory
variable {M : Menu} {p q r : Label} {B : Set Label} {s t₀ : Finset ℚ}

def bary (μ : Measure Label) : Label := ∫ z,z ∂μ
def cost (z : ℝ) (q : Label) :=
  height q+(1/(1+z))*price q+(1/(1+z))*radius q^2/2

def Admits (M : Menu) (s : Finset ℚ) (z : ℝ) (μ : Measure Label) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ q ∂μ,q∈M.kept s) ∧ idx (bary μ)≤z

def Minimizes (M : Menu) (s : Finset ℚ) (z : ℝ) (μ : Measure Label) : Prop :=
  Admits M s z μ ∧ ∀ ρ : Measure Label,Admits M s z ρ → cost z (bary μ)≤cost z (bary ρ)

lemma optimal_cmp (hz : 0≤z) : cost z p≤cost z q ↔ objective z p≤objective z q := by
  have hp : 0<1+z := by positivity
  have h (r : Label) : (1+z)*cost z r=objective z r := by
    unfold cost objective
    field_simp

  rw [← h p,← h q,mul_le_mul_iff_right₀ hp]

lemma Dirac (p : Label) : bary (Measure.dirac p)=p := integral_dirac _ _

lemma Minimizes.optimal {μ : Measure Label} (F : Prepared M) (hz : 0≤z)
    (hm : Minimizes M s z μ) : M.Optimal s z (bary μ) := by
  have : IsProbabilityMeasure μ := hm.1.1
  have hc : IsCompact (M.kept s) := F.compact.union
    (((Finset.finite_toSet s).image _).isCompact)
  obtain ⟨c,hc'⟩ := hc.exists_bound_of_continuousOn (f:=fun q => q) continuousOn_id
  have hi : Integrable (fun q : Label => q) μ :=
    (integrable_const c).mono' continuous_id.aestronglyMeasurable
      (hm.1.2.1.mono fun _ h => hc' _ h)
  refine ⟨convex_closedConvexHull.integral_mem isClosed_closedConvexHull
    (hm.1.2.1.mono fun _ h => subset_closedConvexHull h) hi,hm.1.2.2,?_⟩
  intro q hq hh
  have ha : Admits M s z (Measure.dirac q) :=
    ⟨inferInstance,by simpa [ae_dirac_eq] using hq,by rwa [Dirac]⟩
  apply (optimal_cmp hz).mp
  simpa only [Dirac] using hm.2 _ ha

/-- The comparison holds uniformly for all minimizers of the probability
problem, after the cutoff and the finite ordinary grid have been selected. -/
theorem distributions (F : Prepared M) (he : 0<ε) :
    ∃ k : ℝ,1≤k ∧ ∀ J≥k,∃ s : Finset ℚ,Menu.Within s J ∧
    ∀ t : Finset ℚ,s ⊆ t → Menu.Within t J → ∀ z≥0,∀ μ : Measure Label,
      Minimizes M t z μ →
        1/(1+z)*M.target z-ε ≤ 1/(1+z)*(price (bary μ)+β*radius (bary μ)^2+M.α*idx (bary μ)) := by
  obtain ⟨k,hk,h⟩ := F.average he
  refine ⟨k,hk,fun J hJ => ?_⟩
  obtain ⟨s,hs,hu⟩ := h J hJ
  exact ⟨s,hs,fun t ht hv z hz _ hμ => hu t ht hv z hz _ (hμ.optimal F hz)⟩

end PL01.Family.Coin.Noise.Mean
