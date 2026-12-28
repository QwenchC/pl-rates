import Papers.ValeLower
import Papers.MintDecimals
open Real Set Filter Asymptotics
open scoped Topology
noncomputable section
namespace PL01.Family.Coin.Noise.OracleGame
open Ladder
variable {p ε η b c d q r s t x y z u v w : ℝ}

/-- Original noisy minimax game, jointly at the corner. No restriction on
the ratio of the two parameters. -/
theorem joint :
    (fun z : ℝ × ℝ => V z.1 z.2-benchmark z.1 z.2) =o[corner]
      (fun z => z.1^(5/3:ℝ)+z.1*z.2) := by
  apply isLittleO_iff.mpr
  intro q hq
  filter_upwards [params,noisy_upper hq,noisy_lower hq] with z hz hu hl
  change ‖V z.1 z.2-benchmark z.1 z.2‖≤q*‖unit z.1 z.2‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (unit_pos hz.1.hp hz.2)]
  exact abs_le.mpr ⟨by linarith only [hl],hu⟩

variable {e : ℝ → ℝ} (hn : ∀ᶠ p in 𝓝[>] (0:ℝ),0≤e p)
include hn
theorem along (he : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0)) :
    JointAlong (fun p => V p (e p)) e := by
  have hs : Tendsto (fun p => (p,e p)) (𝓝[>] (0:ℝ)) corner :=
    tendsto_id.prodMk (tendsto_nhdsWithin_iff.mpr ⟨he,hn⟩)
  exact joint.comp_tendsto hs

theorem threshold (ht : Tendsto (fun p => e p/√p) (𝓝[>] (0:ℝ)) (𝓝 b)) :
    Tendsto (fun p => (Fixed.Core.Steps.detValue p 2-V p (e p))/p^(3/2:ℝ))
      (𝓝[>] (0:ℝ)) (𝓝 (2*m-b*slope)) := by
  have h₀ : Tendsto (fun x : ℝ => √x) (𝓝[>] 0) (𝓝 0) := by
    simpa using continuous_sqrt.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  have he : Tendsto e (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := ht.mul h₀
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_mul_cancel₀ _ (sqrt_pos.mpr (mem_Ioi.mp hx)).ne'
  exact Noise.compare hn ht (along hn he)

theorem separation (ht : Tendsto (fun p => e p/√p) (𝓝[>] (0:ℝ)) (𝓝 b)) :
    (b<2*m/slope → ∀ᶠ p in 𝓝[>] (0:ℝ),V p (e p)<Fixed.Core.Steps.detValue p 2) ∧
    (2*m/slope<b → ∀ᶠ p in 𝓝[>] (0:ℝ),Fixed.Core.Steps.detValue p 2<V p (e p)) := by
  constructor
  · intro hb
    have h := sub_pos.mpr ((lt_div_iff₀ slope_pos).mp hb)
    filter_upwards [(threshold hn ht).eventually (lt_mem_nhds h),self_mem_nhdsWithin] with p hp hh
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos (mem_Ioi.mp hh) _),zero_mul] at hp
    exact sub_pos.mp hp
  intro hb
  have h := sub_neg.mpr ((div_lt_iff₀ slope_pos).mp hb)
  filter_upwards [(threshold hn ht).eventually (gt_mem_nhds h),self_mem_nhdsWithin] with p hp hh
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos (mem_Ioi.mp hh) _),zero_mul] at hp
  exact sub_neg.mp hp

end PL01.Family.Coin.Noise.OracleGame
