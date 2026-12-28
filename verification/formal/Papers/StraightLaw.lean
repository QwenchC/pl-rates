import Papers.StraightJet
open Set Real Filter Metric
open scoped Topology NNReal
noncomputable section
namespace PL01.Family.PG.Transfer
variable {ℓ p a b h r t z x y k m v u q s : ℝ}
variable {f g X Y : ℝ → ℝ}
namespace Frame
variable {L : Frame p ℓ}
namespace Spot
variable (D : L.Spot z)
include D

lemma bs_neg (hz : 0<z) : -((1-ℓ)*L.oRate z)/((1+L.o z)^2*scale ℓ z)<0 := by
  have hs := L.sc hz D.hu
  have ho := op L z
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (sub_pos.mpr L.lt) (D.fast hz))) (by positivity)

lemma straight_change (hz : 0<z) :
    Change (-L.sβ) (-L.sL) z (L.sE z) (L.yS z) := by
  refine ⟨_,_,(D.bs_der hz).neg,(D.ls_der hz).neg,neg_pos.mpr (D.bs_neg hz),?_⟩
  have hp := L.hp
  have hg := sub_pos.mpr L.gap
  have hd := sub_pos.mpr L.lt
  have hs := L.sc hz D.hu
  have ho := op L z
  have hv := o_pos L z
  have ht : 0<1+L.o z^2 := by positivity
  have e := D.line_energy
  rw [sE,first,show L.sβ z-ℓ=(1-ℓ)/(1+L.o z) by rw [sβ];ring,yS,oRate]
  field_simp
  linarith only [e,congrArg (fun x => x*L.o z^2) e]

lemma short (hz : 0<z) :
    z^2*(1+ℓ)*L.G z<2*L.diag z*(1+z^2) := by
  rcases le_total ℓ 0 with h|h
  · linarith only [D.mass,mul_nonpos_of_nonpos_of_nonneg h
      (mul_pos (sq_pos_of_pos hz) D.hG).le,mul_le_mul_of_nonneg_right D.hA
      (show 0≤1+z^2 by positivity),sq_nonneg z]
  linarith only [D.mass,mul_nonneg h (mul_pos (show 0<z^4 by positivity) D.hG).le,
    mul_le_mul_of_nonneg_right D.lower_A (show 0≤1+z^2 by positivity),sq_nonneg z]

lemma pace (hz : 0<z) : (1-ℓ)*L.usign z*L.o z < n ℓ z*(1+L.o z^2) := by
  have h1 : L.usign z*(1+z^2)<n ℓ z*L.G z*(1+z^4) := by
    have h := mul_lt_mul_of_pos_right (D.short hz) (wpos D.abs)
    unfold w at h
    unfold usign n Radial.U
    linarith only [h]
  have h2 : (1-ℓ)*L.o z*L.G z*(1+z^4) ≤ (1+z^2)*(1+L.o z^2) := by
    have h := straight L z
    unfold line w at h
    apply le_of_mul_le_mul_left _ (sub_pos.mpr D.qlt)
    have ht := mul_le_mul D.o_ge D.o_ge (sq_nonneg z) (o_pos L z).le
    linarith only [ht,congrArg (fun x => (1+z^4)*x) h]
  apply lt_of_mul_lt_mul_left _ (show 0≤1+z^2 by positivity)
  linarith only [mul_lt_mul_of_pos_right h1 (mul_pos (sub_pos.mpr L.lt) (o_pos L z)),
    mul_le_mul_of_nonneg_left h2 (npos L.lt D.abs).le]

lemma slow (hz : 0<z) : z*(L.oRate z/scale ℓ z) < L.o z := by
  have hw := wpos D.abs
  have hv := npos L.lt D.abs
  have ho := o_pos L z
  have he : 0<1+L.o z^2 := by positivity
  rw [oRate,scale]
  field_simp
  linarith only [D.pace hz]
end Spot
end Frame
end PL01.Family.PG.Transfer
