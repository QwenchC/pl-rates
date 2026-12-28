import Papers.DuneSwitch
open Real Set Filter Asymptotics MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Relative Relative.OneQuery.Haar Relative.OneQuery.Haar.Many
variable {i j l n k d : ℕ} {p a₁ b c t x y z w r s u v h η θ ε δ γ α β₀ τ : ℝ}
variable {q : ℝ}
open Micro

def corner : Filter (ℝ × ℝ) := (𝓝[>] (0:ℝ)) ×ˢ (𝓝[≥] (0:ℝ))
lemma first : Tendsto Prod.fst corner (𝓝[>] (0:ℝ)) := tendsto_fst
lemma second : Tendsto Prod.snd corner (𝓝[≥] (0:ℝ)) := tendsto_snd
lemma params : ∀ᶠ z in corner, Trails.Band z.1 (Trails.eta z.1) ∧ 0≤z.2 :=
  (first.eventually Trails.bands).and (second.eventually self_mem_nhdsWithin)

lemma near_b (hb : 0<b) : ∀ᶠ z in corner,
    Trails.eta z.1∈Ioc (0:ℝ) b ∧ z.2∈Icc (0:ℝ) b := by
  have hv : Tendsto Prod.snd corner (𝓝 (0:ℝ)) := second.mono_right nhdsWithin_le_nhds
  filter_upwards [params,(Trails.eta_small.comp first).eventually (gt_mem_nhds hb),
    hv.eventually (gt_mem_nhds hb)] with z hz he ht
  exact ⟨⟨hz.1.pos,le_of_lt he⟩,hz.2,le_of_lt ht⟩

lemma correction :
    Tendsto (fun z : ℝ × ℝ => ((1+Trails.eta z.1^3)^2-1)*(B+C)) corner (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℝ => ((1+t^3)^2-1)*(B+C)) 0 := by fun_prop
  simpa [Function.comp_def] using hc.tendsto.comp (Trails.eta_small.comp first)

/-- The upper estimate in VI §4 is uniform with no relation between the two
small parameters. The value includes the supremum over ambient dimensions. -/
theorem noisy_upper (hq : 0<q) :
    ∀ᶠ z in corner,V z.1 z.2-benchmark z.1 z.2≤q*unit z.1 z.2 := by
  obtain ⟨b,hb,h⟩ := uniform_upper (show 0<q/8 by positivity)
  filter_upwards [near_b hb,params,correction.eventually (gt_mem_nhds
    (show (0:ℝ)<q/2 by positivity))] with z hz he ht
  have hp := he.1.hp
  have hn := he.2
  apply (transfer_upper he.1 hn (by positivity) (h _ hz.1 _ hz.2)).trans
  refine mul_le_mul_of_nonneg_right ?_ (by unfold unit;positivity)
  linarith only [ht]

end PL01.Family.Coin.Noise.OracleGame
