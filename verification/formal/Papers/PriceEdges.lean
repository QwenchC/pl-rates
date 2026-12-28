import Papers.PriceSpace
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}

namespace Room
variable (H : B.Room T c t)
include H

lemma v_eq (k : ℝ) (hs : 0<B.S t) :
    (B.flow k).w t*(B.S t)^2=B.scaleM T k t*B.U T t := by
  rw [H.scale_eq]
  simp only [Action.Modes.w,flow]
  field_simp

lemma s_eq (k : ℝ) (hs : 0<B.S t) :
    B.charge T k t*(B.flow k).ds t*B.S t=B.scaleM T k t*(t*B.S t+B.rv t) := by
  rw [scale B T hs]
  have := H.hw
  have := H.hn
  have := H.hf
  simp only [Action.Modes.ds,flow,rv,rwgt]
  field_simp
  ring

lemma gap_eq (k : ℝ) (hs : 0<B.S t) :
    (B.flow k).w t*B.S t-B.charge T k t*(B.flow k).ds t=B.scaleM T k t*(T t-t) := by
  apply mul_right_cancel₀ hs.ne'
  rw [sub_mul,H.s_eq k hs, mul_assoc,← sq,H.v_eq k hs,U]
  ring

lemma incoming (k : ℝ) (hs : 0<B.S t) :
    (1-(B.flow k).t t)*(B.scaleM T k t*B.j T t)=
      B.charge T k t*(B.flow k).dt t-(B.flow k).w t*(B.flow k).t t := by
  have he : (B.flow k).dt t=(B.S t+t*(B.flow k).ds t)/B.v := by
    have := B.vp'
    have := H.hw
    have := H.hn
    have := H.hf
    simp only [Action.Modes.dt,Action.Modes.ds,flow]
    field_simp
    unfold w
    ring
  have h1 : B.charge T k t*B.S t=B.scaleM T k t*(1-t^2) := by
    rw [scale B T hs]
    exact (div_mul_cancel₀ _ H.hw.ne').symm
  have h2 : (B.v-t*B.S t)*B.j T t=1-t*T t :=
    mul_div_cancel₀ _ (sub_pos.mpr H.angle).ne'
  rw [he,show (B.flow k).t t=t*B.S t/B.v by rfl]
  have := B.vp'
  field_simp
  linear_combination B.scaleM T k t*h2-h1+t*(H.gap_eq k hs)

lemma outgoing (k : ℝ) (hs : 0<B.S t) :
    (c-B.S t)*(B.scaleM T k t*B.out T c t)=
      (B.flow k).w t*B.S t-B.charge T k t*(B.flow k).ds t+
      B.S t*(B.scaleM T k t*B.drop T c t) := by
  rw [H.gap_eq k hs,drop,out]
  have := H.cp
  field_simp
  ring
end Room
end Seed
end PL01.Family.PG.Transfer
