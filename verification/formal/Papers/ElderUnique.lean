import Papers.ElderCorrection
open Set Filter Real Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.TwoQuery.Dual
set_option maxRecDepth 16000
set_option maxHeartbeats 2600000
open MeasureTheory Metric Interp
open scoped RealInnerProductSpace Interval
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {R a t x y : ℝ} {X : ℝ → E} {d : Data E} {P T : Law a}

open PL01.Family.TwoQuery.Slate
variable {p c : ℝ}
theorem below_threshold (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hp : p∈Ioo (0:ℝ) 1) (h : p≤p₁) : Signed E hp 0 := by
  simpa only [inactive hp h] using repaired E hp

/-- On the real line the two signs of a single step perturbation already
    force the linear correction, even with the displayed error integral. -/
theorem unique_linear (hp : p∈Ioo (0:ℝ) 1) : Signed ℝ hp c ↔ c=(actual hp).P.U 2 := by
  refine ⟨fun h => ?_,fun he => he.symm ▸ repaired ℝ hp⟩
  obtain ⟨hP,hT⟩ := summable_ratios (actual hp)
  have test (Δ : ℝ) : 0≤Δ*((actual hp).P.U 2-c) := by
    let v := retained p-(0+Δ*c)
    let g := flatData (firstStep p-1) v Δ
    have hg : Probes g (firstStep p-1) (nextStep p) (retained p) Δ (0+Δ*c) := by
      constructor <;> simp [g,flatData,v]
      ring
    have hx := flat_travel (a:=(actual hp).a) (firstStep p-1) v Δ 0
    have hy := flat_travel (a:=(actual hp).a) (firstStep p-1) v Δ 1
    have hr₀ : (g 0).rest=0 := by norm_num [g,flatData,Site.rest]
    have hr₁ : (g 1).rest=0 := by norm_num [g,flatData,Site.rest]
    have hn := h Δ 0 g _ _ hg hx hy
    rw [constant_full (actual hp).pos hP hr₀,constant_full (actual hp).pos hT hr₁,
      ← constant_cost (actual hp).P hr₀,← constant_cost (actual hp).T hr₁] at hn
    have he := ((certified hp).signed_iff hg hx hy).mp hn
    have hi : ⟪(g 0).g,(g 2).g⟫=1 := by change ⟪(1:ℝ),(1:ℝ)⟫=1;norm_num
    rwa [hi,mul_one] at he
  linarith only [test 1,test (-1)]

end PL01.Family.TwoQuery.Dual
