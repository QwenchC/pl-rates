import PL01.Preserve
/-! Approximation of any fixed finite gradient descent run, in the same dimension. -/
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace PL01

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {F : Smooth E} {u : ℕ → E} {x o : E} {h p q c : ℝ}

namespace Avg
def bump (n : ℕ) : ContDiffBump (0 : E) :=
  ⟨eps n/2, eps n, half_pos (eps_pos n), half_lt_self (eps_pos n)⟩

omit [CompleteSpace E] in
lemma lim {g : E → W} (hg : Continuous g) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => avg (bump n) (fun t => g (u n-t))) atTop (𝓝 (g x)) := by
  exact ContDiffBump.convolution_tendsto_right (μ:=Measure.addHaar)
    (φ:=fun n => bump n) (g:=fun _ => g) eps_lim
    (Eventually.of_forall fun _ => hg.aestronglyMeasurable)
    ((hg.tendsto x).comp tendsto_snd) hu
end Avg

open Avg
lemma Smooth.iter_lim (F : Smooth E) (x : E) (h : ℝ) (N : ℕ) :
    Tendsto (fun n => (step (F.mollify (bump n)) h)^[N] x) atTop
      (𝓝 ((step F h)^[N] x)) := by
  induction N with
  | zero => exact tendsto_const_nhds
  | succ N ih =>
    simp only [Function.iterate_succ_apply']
    exact ih.sub ((Avg.lim F.cont ih).const_smul h)

def SmoothRatios (p h : ℝ) (N : ℕ) : Set ℝ :=
  {y | ∃ (G : Smooth Plane) (z : Plane), ContDiff ℝ ∞ G.f ∧ PL G p ∧
    (∀ u, 0 ≤ G.f u) ∧ (∃ u, G.f u = 0) ∧ 0 < G.f z ∧
    y = G.f ((step G h)^[N] z) / G.f z}

theorem Basin.approx {G : Smooth Plane} {z v : Plane} {N : ℕ}
    (B : Basin G p v) (hq : 0 < q) (hp : q < p) (hz : 0 < G.f z)
    (hc : 0 ≤ c) (ht : c*G.f z < G.f ((step G h)^[N] z)) :
    ∃ y ∈ SmoothRatios q h N, c < y := by
  obtain ⟨δ,hδ,good⟩ := B.preservation hq hp
  let H := fun n => G.mollify (bump n)
  have h0 : Tendsto (fun n => (H n).f z) atTop (𝓝 (G.f z)) :=
    Avg.lim G.cont_f tendsto_const_nhds
  have h1 : Tendsto (fun n => (H n).f ((step (H n) h)^[N] z)) atTop
      (𝓝 (G.f ((step G h)^[N] z))) :=
    Avg.lim G.cont_f (G.iter_lim z h N)
  have he : Tendsto (fun n => eps n^2/2) atTop (𝓝 0) := by
    simpa using (eps_lim.pow 2).div_const 2
  obtain ⟨n,hn,hz',ht'⟩ := ((eps_lim.eventually (gt_mem_nhds hδ)).and
    ((he.eventually_lt h0 hz).and
      (he.eventually_lt (h1.sub (h0.const_mul c)) (sub_pos.mpr ht)))).exists
  obtain ⟨b,hb,hl,⟨u,hu⟩,pl⟩ := good (bump n) hn
  let D := (H n).subtract b
  have hmin : ∀ u, 0 ≤ D.f u := fun u => sub_nonneg.mpr (hl u)
  have hs : 0 < D.f z := sub_pos.mpr (lt_of_le_of_lt hb.2 hz')
  refine ⟨D.f ((step D h)^[N] z) / D.f z,
    ⟨D,z,(G.mollify_smooth _).sub contDiff_const,pl,hmin,⟨u,sub_eq_zero.mpr hu⟩,hs,rfl⟩,
    (lt_div_iff₀ hs).mpr ?_⟩
  change c*((H n).f z-b) < (H n).f ((step (H n) h)^[N] z)-b
  have hb' : b ≤ eps n^2/2 := hb.2
  linarith only [ht',hb',mul_nonneg hc hb.1]

#print axioms Basin.approx
end PL01
