import Papers.SailSolver
open Real Set Filter Metric Asymptotics
open scoped RealInnerProductSpace Topology ContDiff Interval
noncomputable section
namespace PL01.Family.Coin.Fixed.Core.Saddle
variable {a b c d e f g h i j k l m n o p q r s t u v w x y z α β γ δ ε η κ ν ρ σ θ τ μ Λ : ℝ}

lemma analytic_nn {f : ℝ → ℝ} (h : ContDiffAt ℝ ω f 0)
    (h₀ : ∃ᶠ t in 𝓝[>] (0:ℝ),0≤f t) : ∀ᶠ t in 𝓝[>] (0:ℝ),0≤f t := by
  by_cases he : ∀ᶠ t in 𝓝 (0:ℝ), f t=0
  · exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ a => a.ge
  obtain ⟨n,g,hg,hn,eh⟩ := h.analyticAt.exists_eventuallyEq_pow_smul_nonzero_iff.mpr he
  have ev := eh.filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rcases hn.lt_or_gt with a|a
  · exfalso
    have e := (hg.continuousAt.eventually (gt_mem_nhds a)).filter_mono
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    obtain ⟨t,ht,hg,he,hs⟩ := (h₀.and_eventually (e.and (ev.and self_mem_nhdsWithin))).exists
    rw [he,smul_eq_mul,sub_zero] at ht
    exact ht.not_gt (mul_neg_of_pos_of_neg (pow_pos (mem_Ioi.mp hs) _) (mem_Iio.mp hg))
  filter_upwards [ev,(hg.continuousAt.eventually (lt_mem_nhds a)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t he ht hs
  rw [he,smul_eq_mul,sub_zero]
  exact (mul_pos (pow_pos (mem_Ioi.mp hs) _) (mem_Ioi.mp ht)).le

open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {M : Grid ι} {I J : Finset ι} {U V W : Vec ι} {i j : ι}
variable {A B : Jet ι}
variable {xs ys : List ι} {H : Vec ι}
variable {F : Finset ι}

omit [DecidableEq ι] in
lemma analytic_order {Y : ℝ → Vec ι} (h : ContDiffAt ℝ ω Y 0)
    (hh : ∃ᶠ t in 𝓝[>] (0:ℝ),Decr (Y t) xs) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),Decr (Y t) xs := by
  have hc : ∀ᶠ t in 𝓝[>] (0:ℝ),∀ i j,
      (∃ᶠ s in 𝓝[>] (0:ℝ),Y s j≤Y s i) → Y t j≤Y t i := by
    simp only [eventually_all]
    intro i j a
    have e := analytic_nn (f:=fun x => Y x i-Y x j)
        ((contDiffAt_pi.mp h i).sub (contDiffAt_pi.mp h j))
        (a.mono fun _ he => sub_nonneg.mpr he)
    exact e.mono fun _ he => sub_nonneg.mp he
  filter_upwards [hc] with t ht
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj he
  exact ht _ _ (hh.mono fun _ h => List.pairwise_iff_getElem.mp h _ _ hi hj he)

end PL01.Family.Coin.Fixed.Core.Saddle
