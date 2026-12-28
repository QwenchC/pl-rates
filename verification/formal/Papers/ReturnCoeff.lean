import Papers.ReturnOmega
import Papers.ReturnLift
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
open PL01.Family.PG.Action
namespace Seed
variable {B : Seed p ℓ β L} {T : ℝ → ℝ} {c : ℝ}

open Cutoff
namespace Bend
variable (Z : Polys.Zone (B.z^2) (t/B.z) ℓ)
include Z

def extra (B : Seed p ℓ β L) (t : ℝ) := B.bulk B.tiltMap t+ℓ*t*B.term B.tiltMap t
def missing (B : Seed p ℓ β L) (t : ℝ) := Polys.loss (B.z^2) (t/B.z) B.lineFactor

lemma extra_eq :
    extra B t=Polys.Hone (B.z^2) (t/B.z) ℓ p B.lineFactor := by
  rw [extra,beta_eq Z,Polys.Hone,← price_eq]
  have := B.run.hz
  field_simp

lemma extra_pos : 0≤extra B t := by
  rw [extra_eq Z]
  exact Z.hpos B.run.gap.le B.factor_range

lemma loss_eq :
    B.z+1/B.v-B.term B.tiltMap t=(t+B.z)*missing B t := by
  have h := Z.end_loss B.lineFactor
  rw [← price_eq,show B.z^2*(1+t/B.z)=B.z*(t+B.z) by have := B.run.hz;field_simp;ring] at h
  unfold missing
  apply mul_left_cancel₀ B.run.hz.ne'
  have e : B.z*(1/B.v)=B.lineFactor := by unfold lineFactor;ring
  linear_combination h+e

lemma term_pos (ht : t∈B.arcSet) : 0≤B.term B.tiltMap t :=
  add_nonneg (sub_nonneg.mpr (high Z ht)) (div_nonneg (tip Z ht).le B.vp'.le)

omit Z in
lemma reference (B : Seed p ℓ β L) :
    (B.z+1/B.v)*P ℓ B.S B.F (-B.z)+(1-ℓ*B.z^2)*B.S (-B.z)=1-ℓ := by
  have h := B.first
  have h' := B.second
  unfold Q at h
  unfold P at h' ⊢
  have := B.vp'
  field_simp
  linear_combination B.v*h+h'

lemma reduce (ht : t∈B.arcSet)
    (hs : (t+B.z)*missing B t*P ℓ B.S B.F (-B.z)+(1-ℓ*B.z^2)*B.S (-B.z)≤
      extra B t*B.S t) :
    1-ℓ≤B.term B.tiltMap t*B.F t+B.bulk B.tiltMap t*B.S t := by
  have h1 := mul_le_mul_of_nonneg_left (B.run.end_P ht) (term_pos Z ht)
  have he := reference B
  have hd := loss_eq Z
  rw [← hd] at hs
  unfold extra at hs
  unfold P at h1 he hs
  linarith only [h1,he,hs]
end Bend
end Seed
end PL01.Family.PG.Transfer
