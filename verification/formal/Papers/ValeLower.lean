import Papers.ValeLocal
open Real Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Ladder
variable {p ε η b c d q r s t x y z u v w : ℝ}

lemma joint_low (hq : 0<q) :
    ∀ᶠ z in corner,Micro.test (Trails.eta z.1) z.2-q*((Trails.eta z.1)^2+z.2)≤
      K-game (Trails.eta z.1) z.2 := by
  obtain ⟨d,hd,ht⟩ := large hq
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  have hv : Tendsto Prod.snd corner (𝓝 (0:ℝ)) := second.mono_right nhdsWithin_le_nhds
  have he : Tendsto (fun z : ℝ × ℝ => Trails.eta z.1) corner (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨Trails.eta_small.comp first,params.mono fun _ he => he.1.pos⟩
  filter_upwards [he.eventually (bounded d hq),params,hv.eventually (gt_mem_nhds (mem_Ioi.mp hb))]
    with z h₀ h₁ h₂
  rcases le_or_gt z.2 (d*(Trails.eta z.1)^2) with hl|hl
  · exact h₀ _ ⟨h₁.2,hl⟩
  have hp : 0<z.2 := (mul_pos hd (sq_pos_of_pos h₁.1.pos)).trans hl
  exact h (show z.2∈Ioo (0:ℝ) b from ⟨hp,h₂⟩) _ h₁.1.pos hl.le

lemma unit_pos (hp : 0<p) (he : 0≤ε) : 0<unit p ε := by unfold unit;positivity

lemma adjust (h : Trails.Band p η) (he : 0≤ε) : K*p*η^3≤(2*K*η)*unit p ε := by
  have hk := Growth.Kp
  have hn := h.pos
  have hp := h.hp
  have hs : 1+η^3≤2 := by linarith only [pow_le_one₀ hn.le (show η≤1 by linarith only [h.small]) (n:=3)]
  have hl := (param_power h).2.trans (mul_le_mul_of_nonneg_right hs (by positivity))
  rw [unit,split_power hp]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0≤K*p*η by positivity),
    show 0≤K*η*p*ε by positivity]

theorem noisy_lower (hq : 0<q) :
    ∀ᶠ z in corner,benchmark z.1 z.2-V z.1 z.2≤q*unit z.1 z.2 := by
  have hk := Growth.Kp
  filter_upwards [params,joint_low (show 0<q/8 by positivity),(Trails.eta_small.comp first).eventually
    (gt_mem_nhds (show 0<q/(4*K) by positivity))] with z hz hh ht
  have hv : 2*K*Trails.eta z.1+4*(q/8)≤q := by
    have h := (lt_div_iff₀ (show 0<4*K by positivity)).mp ht
    simp only [Function.comp_apply] at h
    linarith only [h]
  have hw := transfer_lower hz.1 hz.2 (by positivity) hh
  exact hw.trans ((add_le_add (adjust hz.1 hz.2) le_rfl).trans
    (by rw [←add_mul];exact mul_le_mul_of_nonneg_right hv (unit_pos hz.1.hp hz.2).le))

end PL01.Family.Coin.Noise.OracleGame
