import Papers.AngleFormula
import Papers.FanRepeat
/-! A common system of geometric boundary conditions for both stopping rules.
The vertical coordinate is multiplied by k. The added straight piece has
length h measured using its vertical displacement, so dt is exact. -/
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}

structure Seed (p ℓ β L : ℝ) where
  z : ℝ
  v : ℝ
  h : ℝ
  S : ℝ → ℝ
  F : ℝ → ℝ
  run : Orbit p ℓ z S F
  hl : 1<L
  hv : z≤v
  nn : 0≤h
  fp : 0<F (-z)
  first : Q S F (-z)=1-β
  second : P ℓ S F (-z)=(β-ℓ)*v
  stopX : S z+z*h=1-L*S (-z)
  stopY : z*S z+h=v-L*z*S (-z)
  stopW : F z+p*h=L*F (-z)

namespace Frame.Spot
variable {L : Frame p ℓ} (D : L.Spot z)
include D

theorem radial_seed (hz : 0<z) : Nonempty (Seed p ℓ (L.rβ z) (L.rL z)) := by
  have h0 := mul_pos hz D.dp
  have ha : 0≤L.α z := mul_nonneg D.dp.le D.rad_nn
  obtain ⟨S,F,U,hS,hF,hs,hf⟩ := L.arc hz D.hu ha h0.le (add_pos_of_nonneg_of_pos ha h0)
  rw [L.top_eq] at hs
  rw [L.bot_eq] at hf
  have e : S z=L.rρ z := by rw [hs,α,rρ];ring
  refine ⟨⟨z,z,0,S,F,U,D.rad_hi hz,le_rfl,le_rfl,hF.symm ▸ h0,?_,?_,?_,?_,?_⟩⟩
  · rw [Q,hS,hF,α,rβ];ring
  · rw [P,hS,hF]
    linear_combination z*D.d_eq
  · rw [e,hS]
    linear_combination -D.stop
  · rw [e,hS]
    linear_combination -z*D.stop
  rw [hf,hF,rL,α]
  ring
end Frame.Spot
end PL01.Family.PG.Transfer
