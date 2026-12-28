import Papers.ContactBias
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L D t z k s : ℝ}
variable {f g : ℝ → ℝ}

namespace Seed
variable (B : Seed p ℓ β L)
open Fan (Motion)
variable (hk : 0<k) (he : (1-p)*k^2=p-ℓ)

theorem similar : (B.motion hk he).Similar L⁻¹ where
  pos := inv_pos.mpr B.lp
  small := (inv_lt_one₀ B.lp).mpr B.hl
  event t := by
    change (B.path (-t)).Z=(B.path t).Z
    simp [B.reflect,Node.Z,Node.scale]
  evenC t := by
    rw [B.bias,B.bias,B.reflect,Node.fee_scale _ _ _ _ _ (by norm_num)]
    norm_num
  rd t := by
    change (B.path (L⁻¹*t)).Z= -L⁻¹*(B.path t).Z
    rw [B.shrink]
    simp only [Node.Z,Node.scale]
    ring
  cd t := by
    rw [B.bias,B.bias,B.shrink,Node.fee_scale _ _ _ _ _ (by norm_num)]
  nontrivial := B.some_R hk he
  cont := by
    rw [show (B.motion hk he).bias=_ from funext (B.bias hk he)]
    exact B.global_cont hk he .cost
  db t ht := by
    rw [B.at_proj,show (B.motion hk he).bias=_ from funext (B.bias hk he)]
    exact B.global_deriv hk he .cost ht
  inc t ht := by
    rw [B.at_proj]
    exact B.proj_pos ht
end Seed
end PL01.Family.PG.Transfer
