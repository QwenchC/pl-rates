import Papers.ReturnCoeff
import Papers.ReturnScale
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
variable {F : Frame p ℓ}
variable (D : F.Spot B.z) (hl : 3/4≤ℓ)
include D hl

lemma bound (h : B.S (-B.z)=0 ∨ B.v=B.z) (ht : t∈B.arcSet) :
    1-ℓ≤B.term B.tiltMap t*B.F t+B.bulk B.tiltMap t*B.S t := by
  have hz := B.run.hz
  have Z := D.zone hz hl ht
  have h0 := B.run.nn _ B.first_mem
  have hn := B.fp
  have he := extra_pos Z
  have hp : 0≤P ℓ B.S B.F (-B.z) := by
    rw [P,mul_neg,neg_mul,sub_neg_eq_add]
    exact add_nonneg hn.le (mul_nonneg (mul_nonneg (by linarith only [hl]) hz.le) h0.1)
  have G : Orbit.Profile B.run := ⟨hp,gs_bound D hz⟩
  have h1 : R ℓ t*missing B t≤gamma ℓ B.z*extra B t := by
    rw [extra_eq Z]
    exact a1 D hz hl ht B.factor_range
  have h2 :
      B.S (-B.z)*(R ℓ t*(1-ℓ*B.z^2)+ℓ*B.z*(t+B.z)*(R ℓ t*missing B t)) ≤
      B.S (-B.z)*((R ℓ B.z+ℓ*B.z*(t+B.z)*gamma ℓ B.z)*extra B t) := by
    rcases h with h|h
    · simp [h]
    apply mul_le_mul_of_nonneg_left _ h0.1
    rw [extra_eq Z,missing,show B.lineFactor=1 by rw [lineFactor,h,div_self hz.ne']]
    exact a0 D hz hl ht
  have hh := G.gain ht
  simp only [Orbit.level,R_even,P] at hh
  apply reduce Z ht
  apply le_of_mul_le_mul_left _ (Rp F.lt (B.run.inside_arc ht))
  rw [P]
  have hh' : 0≤t+B.z := by linarith only [ht.1]
  linear_combination extra B t*hh+((t+B.z)*B.F (-B.z))*h1+h2

lemma returns (h : (B.v-t*B.S t)*bump B.z t≤c-B.S t) (ht : t∈B.arcSet)
    (hh : B.Room B.tiltMap c t) : B.back B.tiltMap c t≤B.j B.tiltMap t := by
  have Z := D.zone B.run.hz hl ht
  rw [back,j,div_le_div_iff₀ (sub_pos.mpr hh.sl) (sub_pos.mpr hh.angle),flip Z]
  have := tip Z ht
  linear_combination (1-t*B.tiltMap t)*h
end Bend
end Seed
end PL01.Family.PG.Transfer
