import Papers.ModeSeed
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε : ℝ}
variable {f g X Y S F : ℝ → ℝ}
namespace Seed
variable (B : Seed p ℓ β L)

lemma dflux (k : ℝ) (ht : t∈B.arcSet) :
    HasDerivAt (B.flux k)
      (B.flux k t*(t*B.F t-p*B.S t)/(B.F t*w t)) t := by
  have h := B.run.inside_arc ht
  have hp := B.f_pos ht
  have hr := Rp B.run.lt h
  have hg := gp B.run.lt h
  have e := (hasDerivAt_const t (k*(R ℓ B.z*B.F (-B.z)))).div
    (B.run.rfd h) (mul_pos hr hp).ne'
  convert! e using 1
  rw [flux,← Orbit.gamma_R B.run.lt h]
  field_simp
  ring
lemma dincome (k : ℝ) (ht : t∈B.arcSet) :
    HasDerivAt (B.income k) (B.flux k t/(B.F t*w t)) t := by
  have h := B.run.inside_arc ht
  have hf := B.f_pos ht
  have hw := wpos h
  have he := B.run.e_pos
  have e := (((B.dflux k ht).mul (B.run.stroke_d h)).sub_const
    (k*B.mark (-B.z))).div_const (arcE p ℓ B.S B.F 0)
  convert! e using 1
  field_simp
  rw [← B.run.e_same h]
  linear_combination -B.flux k t*(B.run.stroke_eq t)

lemma dbox (k : ℝ) (ht : t∈B.arcSet) :
    HasDerivAt (B.lowBox k) (-B.flux k t*t*B.F t/(B.v*n ℓ t)) t := by
  have h := B.run.inside_arc ht
  have hf := B.f_pos ht
  have hw := wpos h
  have hn := npos B.run.lt h
  have hv := B.vp'
  have hℓ := sub_pos.mpr B.run.lt
  have hd : HasDerivAt w (-2*t) t := by
    unfold w
    convert! (((hasDerivAt_id' t).pow 2).const_sub 1) using 1;ring
  have e := (((B.dflux k ht).mul (B.run.df t h)).mul hd).div_const (B.v*(1-ℓ))
  convert! e using 1
  simp only [Pi.mul_apply]
  field_simp
  unfold w n
  ring
end Seed
end PL01.Family.PG.Transfer
