import Papers.BankNode
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer.Seed.Bank
variable {ℓ p β L a b h r t z x y k m v u q s α ρ σ ε c d g i j o : ℝ}
variable {f X Y T : ℝ → ℝ} {B : Seed p ℓ β L}
open Mirror.Weave
open Cert
namespace Node
variable (N : Node B t q y)
include N

lemma buffer (ha : 0≤a) (hu : a≤1) :
    0≤R ℓ t+y*(R ℓ B.z+ℓ*q*(1+y)*a) := by
  have hp := N.box.lnn
  have hq := N.box.hq
  have hb := N.box.buf
  have hr := Rp B.run.lt B.run.right
  have ht := Rp B.run.lt N.it
  rcases le_total 0 y with hy|hy
  · positivity
  have hy' := neg_nonneg.mpr hy
  linear_combination N.chord' + (-y)*(1+y)*N.rzle + (-y)*ℓ*q*(1+y)*hu + hb

lemma slope_pos (ha : 0≤a) (hu : a≤1) :
    0≤ℓ*(gg q y*ww q y*R ℓ t+wc q ℓ y*a)+cc q ℓ y*R ℓ B.z := by
  have hp := N.box.lnn
  have hq := N.box.hq
  have hb := N.box.buf
  have hr := Rp B.run.lt B.run.right
  have hg := N.box.gp
  have hw := N.box.wp
  have hn := N.box.np
  have hc : ℓ*y*gg q y*ww q y≤cc q ℓ y := le_add_of_nonneg_right (by positivity)
  unfold wc
  linear_combination ℓ*gg q y*ww q y*N.buffer ha hu +
    (R ℓ B.z+ℓ*q*(1+y)*a)*hc

lemma floor_pos (ha : 0≤a) (hu : a≤1) :
    0≤gg q y*ww q y*R ℓ t+wc q ℓ y*a := by
  rcases le_total 0 (cc q ℓ y) with hc|hc
  · have ht := Rp B.run.lt N.it
    have hg := N.box.gp
    have hw := N.box.wp
    have hq := N.box.hq
    have hb := N.box.buf
    unfold wc
    positivity
  apply nonneg_of_mul_nonneg_right _ (show 0<ℓ by linarith only [N.box.hl])
  linarith only [N.slope_pos ha hu,mul_nonpos_of_nonpos_of_nonneg hc (Rp B.run.lt B.run.right).le]

lemma price_le (ha : 0≤a) (hu : a≤1) (hh : h≤height B) :
    price q ℓ y h (R ℓ t) (gamma ℓ B.z) a ≤ price q ℓ y (height B) (R ℓ t) (gamma ℓ B.z) a := by
  have hg := gp B.run.lt B.run.right
  have hd := sub_nonneg.mpr hh
  unfold Cert.price
  rw [← N.gz]
  linear_combination gamma ℓ B.z*(height B-h)*N.slope_pos ha hu

lemma discount (ha : 0≤a) (hu : a≤1) (hh : 0≤h) (hc : wc q ℓ y*b≤wc q ℓ y*a) :
    price q ℓ y h (Cert.nn q ℓ y*(ft q ℓ y/pt q ℓ y)) (fz q ℓ/pz q ℓ) b ≤
      price q ℓ y h (R ℓ t) (gamma ℓ B.z) a := by
  have hp := N.box.lnn
  have hf : 0≤fz q ℓ/pz q ℓ := (div_pos
    (mul_pos N.box.wzp (epos N.box.wzp N.box.nzp)) N.box.pzp).le
  have hg := N.box.gp
  have hw := N.box.wp
  have he := N.floor_pos ha hu
  unfold Cert.price
  linear_combination (1+ℓ*h)*(fz q ℓ/pz q ℓ)*gg q y*ww q y*N.rT +
    (1+ℓ*h)*(fz q ℓ/pz q ℓ)*hc + (1+ℓ*h)*(gg q y*ww q y*R ℓ t+wc q ℓ y*a)*N.gZ

end Node

end PL01.Family.PG.Transfer.Seed.Bank
